# Legacy proof inventory

Each count gives determinism declarations, selector declarations and opaque helpers, in that order.
The comparison uses the archived files and fresh base relations before proof replay.
The last column records independent checks or the work remaining. A declaration count gives no proof credit.

| Chip | Archive | Current | Changed projections | Evidence or next check |
|---|---|---|---|---|
| AddSub | 2 / 1 / 0 | 2 / 1 / 0 | AIR, ports | AddSub row proofs |
| AddSubImm | 2 / 1 / 0 | 2 / 1 / 0 | AIR, ports | Both revisions audited. Selector reused |
| Bitwise | 4 / 1 / 4 | 4 / 1 / 4 | AIR, ports | Lookup projection proofs |
| BitwiseImm | 3 / 1 / 3 | 3 / 1 / 3 | AIR, ports | Both audited. Selector reproved. Byte helpers assumed |
| Bls12381AddAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bls12381Decompress | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bls12381DoubleAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bls12381FpOpAssign | 2 / 1 / 0 | 2 / 1 / 0 | AIR, ports | Review current proofs |
| Bls12831Fp2AddSubAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bls12831Fp2MulAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bn254AddAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bn254DoubleAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bn254Fp2AddSubAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bn254Fp2MulAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Bn254FpOpAssign | 2 / 1 / 0 | 2 / 1 / 0 | AIR, ports | Review current proofs |
| Branch | 6 / 1 / 0 | 6 / 1 / 0 | AIR, ports, statement | Review current proofs |
| Byte | 0 / 0 / 1 | 0 / 0 / 1 | none | Lookup projection proofs |
| CloClz | 1 / 1 / 0 | 1 / 1 / 0 | AIR, ports | Review current proofs |
| DivRem | 4 / 1 / 0 | 4 / 1 / 0 | AIR, ports | Review current proofs |
| EdAddAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| EdDecompress | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Global | 1 / 0 / 0 | — | removed | Absent from the current machine |
| Jump | 3 / 1 / 0 | 3 / 1 / 0 | AIR, ports, statement | CPU transition proofs |
| KeccakSponge | 1 / 0 / 0 | 6 / 1 / 0 | AIR, ports, assumptions, statement | Review current proofs |
| KeccakSpongeControl | 1 / 0 / 1 | 1 / 0 / 1 | AIR, ports | Review current proofs |
| LoadNarrow | 4 / 1 / 1 | 4 / 1 / 1 | AIR, ports, statement | Review current proofs |
| LoadWord | 2 / 1 / 1 | 2 / 1 / 1 | AIR, ports, statement | Memory row proofs |
| Lt | 2 / 1 / 0 | 2 / 1 / 0 | AIR, ports | Review current proofs |
| LtImm | 2 / 1 / 0 | 2 / 1 / 0 | AIR, ports | Review current proofs |
| MemoryBump | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Memory row proofs |
| MemoryGlobalFinalize | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Memory row proofs |
| MemoryGlobalInit | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Memory row proofs |
| MemoryImage | — | 1 / 0 / 0 | new | No archived proof |
| MemoryLocal | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Memory row proofs |
| MemoryProgram | — | 1 / 0 / 0 | new | No archived proof |
| MemoryUnaligned | 4 / 1 / 1 | 4 / 1 / 1 | AIR, ports, statement | Review current proofs |
| MiscInstrs | 8 / 1 / 1 | 8 / 1 / 1 | AIR, ports, statement | Review current proofs |
| MovCond | 3 / 1 / 0 | 3 / 1 / 0 | AIR, ports | Review current proofs |
| Mul | 3 / 1 / 0 | 3 / 1 / 0 | AIR, ports | Review current proofs |
| Poseidon2Permute | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Program | 0 / 0 / 1 | 0 / 0 / 1 | none | Opaque relation |
| Range | 0 / 0 / 1 | 0 / 0 / 1 | none | Lookup projection proofs |
| Secp256k1AddAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Secp256k1Decompress | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Secp256k1DoubleAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Secp256r1AddAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Secp256r1Decompress | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Secp256r1DoubleAssign | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| ShaCompress | 3 / 1 / 3 | 3 / 1 / 3 | AIR, ports | Review current proofs |
| ShaCompressControl | 0 / 0 / 1 | 1 / 0 / 0 | AIR, ports, assumptions, statement | Review current proofs |
| ShaExtend | 1 / 0 / 2 | 1 / 0 / 2 | AIR, ports | Review current proofs |
| ShaExtendControl | 0 / 0 / 1 | 1 / 0 / 0 | AIR, ports, assumptions, statement | Review current proofs |
| ShiftLeft | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| ShiftLeftImm | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Both revisions audited separately |
| ShiftRight | 3 / 1 / 1 | 3 / 1 / 1 | AIR, ports | Review current proofs |
| ShiftRightImm | 3 / 1 / 1 | 3 / 1 / 1 | AIR, ports | Review current proofs |
| StoreNarrow | 2 / 1 / 1 | 2 / 1 / 1 | AIR, ports, statement | Review current proofs |
| StoreWord | 2 / 1 / 1 | 2 / 1 / 1 | AIR, ports, statement | Memory row proofs |
| SysLinux | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| SyscallCore | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| SyscallInstrs | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| SyscallPrecompile | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| U256AddSub | — | 2 / 1 / 0 | new | No archived proof |
| U256Bitwise | — | 4 / 1 / 3 | new | No archived proof |
| U256Compare | — | 6 / 1 / 0 | new | No archived proof |
| U256Copy | — | 1 / 0 / 0 | new | No archived proof |
| U256RevCopy | — | 1 / 0 / 0 | new | No archived proof |
| U256Set | — | 1 / 0 / 0 | new | No archived proof |
| U256Shl | — | 1 / 1 / 0 | new | No archived proof |
| U256Shr | — | 2 / 1 / 0 | new | No archived proof |
| U256Swap | — | 1 / 0 / 0 | new | No archived proof |
| U256XU2048Mul | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
| Uint256MulMod | 1 / 0 / 0 | 1 / 0 / 0 | AIR, ports | Review current proofs |
