"""Rebuild Ethos and load CPC rules from verified source archives."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile


HERE = Path(__file__).resolve().parent
LOCK = json.loads((HERE / 'lock.json').read_bytes())


def require(condition, message):
    if not condition:
        raise ValueError(message)


def archive(cache, project, ref, offline):
    path = cache / (project + '.tar.gz')
    expected = LOCK[project]['archive_sha256']
    if not path.exists() and not offline:
        cache.mkdir(parents=True, exist_ok=True)
        url = f'https://codeload.github.com/cvc5/{project}/tar.gz/{ref}'
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            download = Path(tmp) / path.name
            subprocess.run(['curl', '--proto', '=https', '-fsSL', '--max-time', '180',
                            url, '-o', download], check=True)
            require(sha256(download.read_bytes()).hexdigest() == expected, f'{project} download digest')
            download.replace(path)
    data = path.read_bytes()
    require(sha256(data).hexdigest() == expected, f'{project} cached archive digest')
    return data


def extract(data, destination, prefix):
    # Only regular files below the pinned source root. Works on Python 3.11.
    from io import BytesIO
    with tarfile.open(fileobj=BytesIO(data), mode='r:gz') as tar:
        for entry in tar:
            if entry.isfile() and entry.name.startswith(prefix + '/'):
                rel = Path(entry.name).relative_to(prefix)
                require('..' not in rel.parts, 'invalid archive path')
                target = destination / rel
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_bytes(tar.extractfile(entry).read())


def build(cache, tmp, offline):
    rev = LOCK['ethos']['revision']
    tag = 'cvc5-' + LOCK['cvc5']['version']
    ethos, cpc, out = tmp / 'source', tmp / 'cpc', tmp / 'build'
    extract(archive(cache, 'ethos', rev, offline), ethos, f'ethos-{rev}')
    extract(archive(cache, 'cvc5', 'refs/tags/' + tag, offline), cpc, f'cvc5-{tag}/proofs/eo/cpc')
    digest = sha256()
    for path in sorted(cpc.rglob('*')):
        if path.is_file():
            digest.update(path.relative_to(cpc).as_posix().encode() + b'\0' + sha256(path.read_bytes()).digest())
    require(digest.hexdigest() == LOCK['cvc5']['cpc_tree_sha256'], 'CPC rule digest')
    subprocess.run(['cmake', '-S', ethos, '-B', out, '-DCMAKE_BUILD_TYPE=Release'], check=True)
    subprocess.run(['cmake', '--build', out, '--parallel', '2'], check=True)
    return out / 'src/ethos', cpc / 'Cpc.eo'
