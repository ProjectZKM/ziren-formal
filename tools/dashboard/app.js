"use strict";
const $ = id => document.getElementById(id);
const {projects} = JSON.parse($("report").textContent);
const data = projects.goat;
const {coverage, properties, history: replay, scenarios, comparison: diff} = data;
const programs = data.regions.programs;
const rows = programs.flatMap(p => p.regions.map((r, index) => ({
  ...r, entry:p.entry, index, ops:p.ops,
  spec: scenarios?.regions.find(x=>x.entry===p.entry && x.index===index)
})));
const guards = coverage.flatMap(g => ["pass","fail"].map(side=>({
  base:g[side]>0, current:g[side]+g[side==="pass"?"addedPass":"addedFail"]>0
})));
const count = (list, test) => list.filter(test).length;
const total = count(guards, g=>g.current), initial = count(guards, g=>g.base);
const repo = "https://github.com/ProjectZKM/ziren-formal", G = "Composition/BitVM/";
const icons = {
  grid:"M3 3h7v7H3zM14 3h7v7h-7zM3 14h7v7H3zM14 14h7v7h-7z",
  layers:"m12 3 10 5-10 5L2 8zM2 12l10 5 10-5M2 16l10 5 10-5",
  branch:"M6 8v8m0-4c7 0 12-1 12-4M6 8a2.5 2.5 0 1 1 .01 0M6 21a2.5 2.5 0 1 1 .01 0M18 8a2.5 2.5 0 1 1 .01 0",
  shield:"M12 3 3.5 6v6q0 6 8.5 10 8.5-4 8.5-10V6zM8 12l3 3 5-6",
  list:"M9 5h12M9 12h12M9 19h12M3 5l1 1 2-3M3 12l1 1 2-3M3 19l1 1 2-3",
  ring:"M19 13a8 8 0 1 1-9-10v10zM14 2v7h7q-1-6-7-7z",
  diff:"M3 7h18l-4-4m4 14H3l4 4",
  replay:"M3 4v6h6M3.2 10a9 9 0 1 1 2 9M12 7v5l4 2",
  file:"M6 2h8l5 5v15H5V2zM14 2v6h5M9 12h6M9 16h6",
  arrow:"M9 6l6 6-6 6", out:"M7 17 17 7M7 7h10v10",
  download:"M12 3v12m-5-5 5 5 5-5M4 15v5h16v-5",
  close:"M6 6l12 12M6 18 18 6", code:"m7 7-5 5 5 5M17 7l5 5-5 5M14 4l-4 16",
  commit:"M2 12h5m10 0h5m-5 0a5 5 0 1 1-10 0 5 5 0 1 1 10 0",
  check:"M4 12l5 5L20 6", play:"M6 4v16l14-8z", target:"M12 3a9 9 0 1 1-.01 0M12 8a4 4 0 1 1-.01 0",
};
const icon = key => `<svg class="ico" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.7" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="${icons[key]}"/></svg>`;
const esc = x => String(x).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const json = x => `<pre>${esc(JSON.stringify(x,null,2))}</pre>`;
const go = (page,title) => `<a class="link" href="#${page}">${title} ${icon("arrow")}</a>`;
const ref = (path,title) => `<a class="link" target="_blank" rel="noopener noreferrer" href="${repo}/blob/${data.revision}/${esc(path)}">${esc(title)} ${icon("out")}</a>`;
const badge = (text,tone="") => `<span class="pill ${tone}">${esc(text)}</span>`;
const tags = s => badge(s, ({witness:"good",covered:"good",infeasible:"purple",unknown:"warn",missing:"warn",violation:"bad",conflict:"bad"})[s]);
const head = (title,description,action="")=>`<div class="head"><div><h2>${title}</h2>${description?`<p>${description}</p>`:""}</div>${action}</div>`;
const title = (t,sub,action="") => `<div class="row spread title gap"><div><h1>${t}</h1><p>${sub}</p></div>${action}</div>`;
const empty = (t,desc) => `<div class="panel empty"><h2>${t}</h2><p>${desc}</p></div>`;
const note = t => `<div class="hint">${t}</div>`;
const table = (names,body) => `<div class="scroll"><table><thead><tr>${names.map(n=>`<th>${n}</th>`).join("")}</tr></thead><tbody>${body}</tbody></table></div>`;
const tr = (key,cells) => `<tr data-open="${key}">${cells.map((x,i)=>`<td>${i?x:`<button data-open="${key}">${x}</button>`}</td>`).join("")}<td class="arrow">${icon("arrow")}</td></tr>`;
const pages = {
  overview:["Overview","grid",overview],
  models:["Models","code",modelPage],
  properties:["Properties","shield",propertyPage],
  regions:["Regions","branch",regionPage],
  scenarios:["Scenarios","list",scenarioPage],
  coverage:["Guard coverage","ring",coveragePage],
  diff:["Semantic diff","diff",diffPage],
  replay:["Replay","replay",replayPage],
  sources:["Sources","file",sourcePage]
};
const metric = (href,i,tone,label,value,suffix,desc) =>
  `<a href="#${href}" class="metric"><div class="row spread"><span class="name">${label}</span><span class="mark ${tone}">${icon(i)}</span></div>
  <div class="value"><b>${value}</b><span class="suffix">${suffix}</span></div><small>${desc}</small></a>`;

// Only observed, committed transitions between these projected peg-in / withdrawal pairs.
const nodes = [
  ["Initial",60,78],["Pending",189,78],["Withdrawable",333,78],["Graph posted",484,78],
  ["Initialized",642,78],["Canceled",484,178],["Processing",642,178]
];
function stateIndex(s){
  const withdrawal=s.withdraw[0].split(".")[1];
  if(withdrawal!=="none") return nodes.findIndex(([name])=>name.toLowerCase()===withdrawal);
  if(s.graph[0]) return 3;
  return ["none","pending","withdrawable"].indexOf(s.pegins[0][0].split(".")[1]);
}
const edges=rows.flatMap((r,i)=>r.sample && r.commit?[{
  a:stateIndex(r.sample.before), b:stateIndex(r.sample.after), name:r.entry, i
}]:[]);
let selected=4;
const compact=matchMedia("(max-width: 620px)");
const narrow=[[86,66],[257,66],[257,147],[86,147],[86,230],[257,230],[86,314]];
function placement(i){return compact.matches?narrow[i]:nodes[i].slice(1)}
compact.addEventListener("change",()=>{if($("graph")) $("graph").innerHTML=graph();});
function graph(){
  const points=new Set(edges.flatMap(e=>[e.a,e.b]));
  if(!points.size) return empty("No committed samples","This search has no recorded transitions.");
  if(!points.has(selected)) selected=edges[0].a;
  const labels=["Request","Post data","Post graph","Initialize"];
  const line=(d,label,x,y)=>`<path d="${d}" fill="none" stroke="#72948f" stroke-width="1.6" marker-end="url(#tip)"/><text x="${x}" y="${y}" text-anchor="middle" font-size="10.8" fill="#526d76">${label}</text>`;
  const width=i=>[80,93,117,116,108,99,110][i];
  const paths=edges.map(({a,b})=>{
    if(a===b){
      const [x,y]=placement(a);
      return line(`M${x-19} ${y-19}c-19-35 57-35 38-2`,a===0?"Unlock":"Answer",x,y-53);
    }
    if(compact.matches){
      switch(a+"-"+b){
        case "0-1": return line("M126 66 H205","Request",166,55);
        case "1-2": return line("M257 85 V124","Post data",291,108);
        case "2-3": return line("M198 147 H149","Post graph",174,116);
        case "3-4": return line("M86 166 V207","Initialize",121,190);
        case "4-5": return line("M140 220 H203","Cancel",172,209);
        case "5-4": return line("M208 241 H145","Retry",176,257);
        case "4-6": return line("M86 249 V291","Proceed",121,273);
      }
    }
    if(a<4 && b===a+1){
      const [,x,y]=nodes[a], x2=nodes[b][1];
      return line(`M${x+width(a)/2} ${y} H${x2-width(b)/2-5}`,labels[a],(x+x2)/2, a===3?y-32:y+41);
    }
    if(a===4 && b===6) return line("M642 97 V155","Proceed",670,134);
    if(a===4 && b===5) return line("M600 97 V114 Q600 124 590 124 H480 Q470 124 470 134 V156","Cancel",528,117);
    if(a===5 && b===4) return line("M500 159 V153 Q500 141 512 141 H604 Q616 141 616 129 V101","Retry",558,157);
    return "";
  }).join("");
  const controls=nodes.map(([name],i)=>{
    const [x,y]=placement(i);
    if(!points.has(i))return "";
    const chosen=selected===i;
    return `<g data-node="${i}" tabindex="0" role="button" aria-label="${name}" aria-pressed="${chosen}">
    ${chosen?`<rect x="${x-width(i)/2-4}" y="${y-23}" width="${width(i)+8}" height="46" rx="13" fill="#ceeae3"/>`:""}
    <rect x="${x-width(i)/2}" y="${y-19}" width="${width(i)}" height="38" rx="9" stroke="${chosen?"#08775f":"#b8cecc"}" fill="${chosen?"#07816a":"#fff"}"/>
    <circle cx="${x-width(i)/2+14}" cy="${y}" r="3.6" fill="${chosen?"#aaf2d4":"#19af91"}"/>
    <text x="${x+7}" y="${y+4}" text-anchor="middle" font-size="12.2" font-weight="600" fill="${chosen?"#fff":"#254347"}">${name}</text></g>`;
  }).join("");

  return `<div class="map"><svg role="group" aria-label="Committed transitions from representative samples" viewBox="${compact.matches?"0 0 342 356":"0 0 724 215"}">
  <defs><marker id="tip" markerWidth="6" markerHeight="6" refX="5" refY="3" orient="auto"><path d="M0 0 6 3 0 6Z" fill="#72948f"/></marker></defs>
  ${paths}${controls}</svg></div>
  <div class="mapfoot row spread"><div><h3>${nodes[selected][0]}</h3><p>${count(edges,e=>e.b===selected)} incoming · ${count(edges,e=>e.a===selected)} outgoing transitions</p></div>
  <button class="link" data-open="node-${selected}">Inspect transitions ${icon("arrow")}</button></div>`;
}
function outcomes(){
  const types=[["witness","Reachable","#11a187"],["infeasible","Excluded","#8976ca"],["unknown","Unknown","#d0953a"]];
  let angle=0;
  const sectors=types.map(([key,,color])=>{
    const next=angle+360*count(rows,r=>r.status===key)/rows.length;
    const part=next>angle?`${color} ${angle}deg ${next-.8}deg, white ${next-.8}deg ${next}deg`:"";
    angle=next;return part;
  }).filter(Boolean).join(",");
  return `<section class="panel outcomes">${head("Region outcomes","",go("regions","All regions"))}
    <div class="ring" style="background:conic-gradient(${sectors})"><div><b>${rows.length}</b><small>Regions</small></div></div>
    <div class="legend">${types.map(([key,t,c])=>{
      const n=count(rows,r=>r.status===key);
      return `<a href="#regions/${key}" class="row"><span class="dot" style="color:${c}"></span><span class="flex">${t}</span><b>${n}</b><small>${Math.round(n/rows.length*100)}%</small></a>`;
    }).join("")}</div></section>`;
}
function overview(){
  const seen=count(rows,r=>r.status==="witness");
  const gaps=scenarios?.summary;
  return title("Verification overview","Gateway and StakeManagement across the BitVM L2 contracts.",`<button class="action" id="export">${icon("download")} Export snapshot</button>`)+
    `<div class="metrics">
    ${metric("coverage","target","good","Guard outcomes",total," / "+guards.length,`${initial} baseline · +${total-initial} targeted`)}
    ${metric("regions","branch","purple","Reachable regions",seen," / "+rows.length,`${data.regions.states} storage projections`)}
    ${metric("scenarios","list","blue","Scenario gaps",gaps?.missing??"Unknown","",gaps?`${gaps.conflict} conflicts · ${gaps.unknown} unknown`:"No report supplied")}
    ${metric("replay","replay","good","Local replay",replay?.result==="Match"?replay.calls.length:replay?.result??"Unknown",replay?.result==="Match"?" calls":"",replay?.result==="Match"?"All observations match":"See replay evidence")}
    </div><div class="duo">
    <section class="panel graphpanel">${head("Gateway transitions","Committed samples grouped by storage status.",badge("Interactive","good"))}<div id="graph">${graph()}</div></section>
    ${outcomes()}</div>
    <section class="panel entries">${head("Entry points","",go("coverage","Guard coverage"))}
    ${table(["Gateway entry","Guard outcomes","Reachable","Excluded","Scenario gaps",""],programs.map((p,i)=>{
      const sites=coverage.filter(g=>g.entry===p.entry);
      const bars=sites.flatMap(g=>["pass","fail"].map(k=>g[k]?"base":g[k==="pass"?"addedPass":"addedFail"]?"added":"absent"));
      const scenariosForEntry=scenarios?.regions.filter(r=>r.entry===p.entry);
      return tr("entry-"+i,[`<code>${esc(p.entry)}</code>`,
        bars.length?`<div class="row"><div class="bar">${bars.map(t=>`<i class="${t}"></i>`).join("")}</div>${count(bars,t=>t!=="absent")}/${bars.length}</div>`:"No guards",
        count(p.regions,r=>r.status==="witness"),count(p.regions,r=>r.status==="infeasible"),scenariosForEntry?count(scenariosForEntry,r=>r.status==="missing"):"—"]);
    }).join(""))}
    ${note("Coverage counts both outcomes of each projected guard. Purple segments are targeted rejections. Settlement routes are outside this partition.")}</section>`;
}

function modelPage(){
  return title("Executable models","Source previews from the revision shown in this snapshot.") +
    data.models.map(m=>`<section class="panel">
      ${head(esc(m.title),esc(m.scope),ref(m.path,"View source"))}
      <details class="pad"><summary>Lean definitions</summary><pre>${esc(m.source)}</pre></details></section>`).join("");
}
function propertyPage(){
  return title("Business properties","Selected Lean statements and the assumptions behind them.")+
    `<div class="cards">${properties.map(p=>`<article class="panel card pad">
      <div class="row">${badge(p.group,p.group==="Gateway"?"good":"blue")}<code>${esc(p.name)}</code></div>
      <p>${esc(p.description)}</p><div class="row gap">${ref(p.path+"#L"+p.line,"Lean theorem")}
      ${ref(p.group==="Gateway"?"tests/Gateway.lean":"Projects/BitVML2Contracts/Lifecycle/Audit.lean","Axiom audit")}</div>
      </article>`).join("")}</div>
    <p>Scope depends on each theorem’s hypotheses. Open the proof to review the ledger and token assumptions.</p>`;
}
const regionName=r=>`<code>${esc(r.entry)}</code> <span class="num">· ${r.index}</span>`;
const regionLink=(r,i)=>tr("region-"+i,[regionName(r),tags(r.status),badge(r.commit?"Commit":"Rollback",r.commit?"good":""),r.sample?r.sample.history.length:"—",tags(r.spec?.status??"unknown")]);
function matching(view){
  const entry=$("entry").value, mode=$("mode").value, needle=$("search").value.toLowerCase();
  const scenario=view==="scenarios";
  const filtered=rows.map((r,i)=>{
    const status=scenario?r.spec?.status:r.status;
    if(entry && r.entry!==entry || mode && status!==mode ||
      ![r.entry,...(r.spec?.matches||[])].join(" ").toLowerCase().includes(needle)) return "";
    return scenario?tr("region-"+i,[regionName(r),tags(status),esc(r.spec.matches.join(", ")||"—"),tags(r.status)])
      :regionLink(r,i);
  }).filter(Boolean);
  $("results").innerHTML=filtered.length?`<section class="panel">${table(scenario?
    ["When · entry and region","Analysis","Matching rules","Reachability",""]:
    ["Entry and region","Reachability","Outcome","Setup calls","Scenario",""],filtered.join(""))}
    ${note(`${filtered.length} of ${rows.length} regions. Region indices start at zero within each entry.`)}</section>`:
    empty("No matching regions","The selected filters match no regions in this report.");
}
function filters(modes,value){
  return `<div class="filter"><input type="search" id="search" placeholder="Search entry or rule" aria-label="Search entry or rule">
    <select id="entry" aria-label="Entry"><option value="">All entries</option>${programs.map(p=>`<option>${esc(p.entry)}</option>`).join("")}</select>
    <select id="mode" aria-label="Status"><option value="">All statuses</option>${modes.map(m=>`<option ${m===value?"selected":""}>${m}</option>`).join("")}</select></div>
    <div id="results"></div>`;
}
function regionPage(value){
  return title("Behavior regions",`${data.regions.inputs} argument tuples per entry · search depth ${data.regions.depth} · ${data.regions.states} storage projections`,
    ref(G+"Regions/Proofs.lean","Partition proof"))+
    `<section class="panel pad"><p>Witnesses are reachable in the sample world. Exclusions require a Lean proof. A bounded search miss remains unknown.</p></section>`+
    filters(["witness","infeasible","unknown"],value);
}
function scenarioPage(value){
  const heading=title("Scenario discovery","Compare Given conditions and Then outcomes with the observed Gateway regions.");
  if(!scenarios) return heading+empty("Scenario coverage unknown","Supply a scenario report to analyze gaps, conflicts and outcomes. Unclassified regions are never counted as covered.");
  const s=scenarios.summary;
  const unreachable=count(scenarios.scenarios,r=>r.status==="unreachable");
  return heading+`<section class="panel pad row wrap gap">${Object.entries(s).map(([k,v])=>`<a href="#scenarios/${esc(k)}" class="row">${tags(k)}<b>${esc(v)}</b></a>`).join("")}</section>`+
    filters(Object.keys(s),value)+
    `<section class="panel">${head("Given / When / Then",`${scenarios.scenarios.length} rules · ${unreachable} match only excluded paths.`)}
    ${table(["Rule","When","Status","Regions",""],scenarios.scenarios.map((s,i)=>tr("spec-"+i,
      [esc(s.id),esc(s.entry),tags(s.status),esc(s.indices.join(", ")||"—")])).join(""))}</section>`;
}
function coveragePage(){
  return title("Guard coverage",`${initial} of ${guards.length} baseline outcomes · ${total} after targeted rejections`,ref("tests/GatewayCoverage.lean","Lean traces"))+
    `<section class="panel">${head("Projected checks","Counts are visits in the ordinary matrix and the added prefixes.")}
    ${table(["Entry · operation","Guard","Pass","Reject","Added pass","Added reject","Setup",""],coverage.map((g,i)=>
      tr("guard-"+i,[regionName({...g,index:g.op}),esc(g.guard),g.pass,g.fail,g.addedPass,g.addedFail,
                     g.rejectionSetup==="-"?"—":badge(g.rejectionSetup,g.rejectionSetup==="calls"?"good":"warn")])).join(""))}
    ${note("Synthetic input changes a withdrawal reference after initialization. It does not establish reachability. Omitted Solidity checks and the settlement routes are outside this measure.")}</section>`;
}
function diffPage(){
  const h=title("Semantic diff","Compare success, storage and events with the same inputs and evaluator.",ref(G+"SemanticDiff/Matrix.lean","Input matrix"));
  if(!diff) return h+empty("Comparison unknown","Pass a complete SemanticDiff JSON report to inspect changes.");
  const rev=x=>`<a class="link" href="${repo}/commit/${x.commit}" target="_blank" rel="noopener"><code>${x.commit.slice(0,10)}</code>${icon("out")}</a>`;
  return h+`<section class="panel pad"><div class="row wrap gap">${rev(diff.base)} ${icon("diff")} ${rev(diff.candidate)}
    <span class="flex"></span>${badge(diff.compared.toLocaleString("en-US")+" comparisons","blue")}${badge(diff.differences+" changed",diff.differences?"warn":"good")}</div>
    <pre>lake env python3 Composition/BitVM/SemanticDiff/compare.py ${diff.base.commit} ${diff.candidate.commit}</pre></section>`+
    (diff.differences?`<section class="panel">${table(["Entry","Effect","Changed fields",""],diff.conditions.map((r,i)=>tr("diff-"+i,[esc(r.entry),esc(r.effect),esc(r.changed.join(", "))])).join(""))}</section>`:
    empty("No change in the compared calls","These finite inputs include synthetic states. Agreement on them does not establish general program equivalence."))+
    `<p>Scope covers eight ordinary Gateway entries. Settlement, token balances and external guards remain outside this comparison.</p>`;
}
function replayPage(){
  const h=title("Offline replay","Ordered Foundry observations compared with independent Lean predictions.",ref(G+"History/Capture.sol","Capture harness"));
  if(!replay) return h+empty("Replay unknown","No history was supplied. No production transactions are available in this snapshot.");
  return h+`<section class="panel">${head("Single operator · one graph",replay.result==="Match"?
    "Local Foundry proxies, with the fixture light client. Production history is unknown.":
    `Stopped at index ${replay.index}. ${esc(replay.reason||"Observation mismatch")}`,
    badge(replay.result,replay.result==="Match"?"good":replay.result==="Unknown"?"warn":"bad"))}
    ${table(["Index","Call","Local block","Amount","Result","Comparison",""],replay.calls.map((r,i)=>
       tr("call-"+i,[i,esc(r.call),r.block,r.amount,r.actual[0]==="1"?"Commit":"Rollback",
       r.actual.every((x,j)=>x===r.expected[j])?badge("Match","good"):badge("Mismatch","bad")])).join(""))}
    ${note("The grid stops at the first difference or unsupported input. Select a call for all eight observations.")}</section>
    <details class="panel pad"><summary>Expected deployment and evidence</summary>${json(replay.binding)}${json(replay.evidence)}</details>`;
}
function sourcePage(){
  const files=[
    ["Gateway programs",G+"Machine/Extraction.lean","Projection"],["StakeManagement","Projects/BitVML2Contracts/Lifecycle/Extracted.lean","Projection"],
    ["Unified transaction model",G+"Execution/Model.lean","Semantics"],["Rollback and history",G+"Execution/Proofs.lean","Proofs"],
    ["Guard outcomes",G+"Coverage/coverage.tsv","Report"],["Targeted rejections",G+"Coverage/Guards.sol","Foundry"],
    ["Reachability witnesses",G+"Regions/regions.json","Report"],["Region certificates",G+"Regions/check.py","Audit"],
    ["Revision comparison",G+"SemanticDiff/check.py","Tests"],["Replay input profile",G+"History/inputs.json","Fixture"],
    ["Claim registry","STATUS.md","Audit"],["Source revisions","sources.json","Source pins"]
  ];
  return title("Source and evidence","This offline artifact does not refresh or contact an RPC endpoint.")+
    `<section class="panel">${head("Repository",`Source revision ${esc(data.revision)}`)}
    ${table(["Artifact","Kind","Path"],files.map(([name,path,kind])=>`<tr><td>${name}</td><td>${kind}</td><td>${ref(path,path)}</td></tr>`).join(""))}</section>
    <section class="panel pad"><h2>Report fingerprints</h2><p>SHA-256 values identify the build inputs. A digest alone does not authenticate a report.</p>${json(data.hashes)}</section>`;
}

function inspect(key){
  const [type,index]=key.split("-"), i=Number(index);
  const detail=$("detail");
  let heading="", body="";
  const jump=(row,n)=>`<button class="link" data-open="region-${n}">${regionName(row)} ${icon("arrow")}</button>`;
  if(type==="entry"){
    const p=programs[i];
    heading=p.entry;
    body=`<p>Extracted operations in execution order.</p>${json(p.ops)}
      ${ref(G+"Machine/Extraction.lean","Generated program")}
      <h3>Behavior regions</h3>${table(["Region","Path","Test outcomes"],rows.map((r,n)=>r.entry===p.entry?
      `<tr><td>${jump(r,n)}</td><td>${tags(r.status)}</td><td>${r.commit?"Commit":"Rollback"}</td></tr>`:"").join(""))}`;
  }else if(type==="node"){
    heading=nodes[i][0];
    body=`<p>These transitions join observed storage states by the first peg-in status, graph presence and withdrawal status. Multiple concrete states can share one node.</p>`+
      table(["From","To","Witness"],edges.filter(e=>e.a===i||e.b===i).map(e=>
        `<tr><td>${nodes[e.a][0]}</td><td>${nodes[e.b][0]}</td><td>${jump(rows[e.i],e.i)}</td></tr>`).join(""));
  }else if(type==="region"){
    const r=rows[i];
    heading=r.entry+" · "+r.index;
    body=`<div class="row">${tags(r.status)} ${badge(r.commit?"Commit":"Rollback")} ${tags(r.spec?.status??"unknown")}</div>
      <h3>Evaluated prefix</h3>
      ${table(["Operation","Result"],r.tests.map((ts,n)=>`<tr><td><code>${esc(r.ops[n])}</code></td>
        <td>${ts.length?ts.map(x=>x?badge("True","good"):badge("False","warn")).join(" "):"Write"}</td></tr>`).join(""))}
      ${r.spec?`<h3>Matching rules</h3><div class="row">${r.spec.matches.map(id=>`<button class="link" data-open="spec-${scenarios.scenarios.findIndex(s=>s.id===id)}">${esc(id)}</button>`).join(" ")||"None"}</div>
      ${r.spec.conflicts.length||r.spec.violations.length?json({conflicts:r.spec.conflicts,violations:r.spec.violations}):""}`:""}
      ${r.sample?`<h3>Witness</h3><p>Arguments list the instance, posted peg-in ID, posted kickoff ID and raw transaction ID.</p>
      ${json({history:r.sample.history,input:r.sample.input})}<h3>Storage projection</h3>${json({before:r.sample.before,after:r.sample.after})}`:
      `<p>${r.status==="infeasible"?"The reachable binding invariant excludes this path.":"No witness was found at the search bound."}</p>`}
      <div class="row gap">${ref(G+"Regions/Proofs.lean","Reachability proof")} ${ref(G+"Regions/regions.json","Region report")}</div>`;
  }else if(type==="guard"){
    const g=coverage[i];
    heading=g.entry+" · "+g.guard;
    body=`<p>Matrix and targeted visits at operation ${g.op}.</p>${json(g)}<div class="row gap">
      ${ref("tests/GatewayCoverage.lean","Projected guard checks")} ${ref(G+"Coverage/Guards.sol","Foundry rollback tests")}</div>`;
  }else if(type==="spec"){
    const r=scenarios.scenarios[i];
    heading=r.id;
    body=`<div class="row">${tags(r.status)}</div>
      <h3>Given</h3>${json(r.given)}
      <h3>When</h3><code>${esc(r.entry)}</code>
      <h3>Then</h3>${json(r.then)}
      <h3>Regions</h3><div class="row">${rows.map((x,n)=>x.entry===r.entry&&r.indices.includes(x.index)?jump(x,n):"").join("")||"No matching region"}</div>`;
  }else if(type==="call"){
    const {expected,actual,...meta}=replay.calls[i];
    heading=meta.call+" · "+i;
    body=`<p>Raw units in the local Foundry profile. Each column comes from a separate executor.</p>
      ${table(["Field","Lean","Observed"],replay.fields.map((f,n)=>
       `<tr><td>${esc(f)}</td><td><code>${expected[n]}</code></td><td class="${actual[n]===expected[n]?"":"bad"}"><code>${actual[n]}</code></td></tr>`).join(""))}
      ${json(meta)}<div class="row gap">${ref("tests/BitVMHistory.lean","Lean runner")} ${ref(G+"History/replay.py","Comparison")}</div>`;
  }else if(type==="diff"){
    const r=diff.conditions[i];
    heading=r.entry;
    const sample=diff.cases.find(c=>[c.entry,c.fixture,c.pegin,c.withdrawal].join("/")===r.example);
    body=`<h3>Changed conditions</h3>${json(r)}
      <h3>Reproduce</h3><pre>lake env python3 Composition/BitVM/SemanticDiff/compare.py ${diff.base.commit} ${diff.candidate.commit} --case ${esc(r.example)}</pre>
      <h3>Representative observations</h3>${json(sample)}`;
  }else return;
  detail.innerHTML=`<div class="row spread"><span class="eyebrow">Evidence</span><button class="close" aria-label="Close">${icon("close")}</button></div>
    <div class="title"><h2>${esc(heading)}</h2></div>${body}`;
  if(!detail.open)detail.showModal();
  detail.scrollTop=0;
  detail.querySelector(".close").focus({preventScroll:true});
}
function projectOverview(p, key){
  const modules=[...new Set(p.properties.map(r=>r.group))];
  const path=key+"/";
  return title(esc(p.label),esc(p.scope),`<button class="action" id="export">${icon("download")} Export snapshot</button>`)+
    `<div class="metrics">
    ${metric(path+"properties","shield","good","Claims",p.properties.length,"","Selected from the registry")}
    ${metric(path+"properties","layers","blue","Modules",modules.length,"","Lean claim files")}
    ${metric(path+"sources","commit","purple","Source pin",`<code>${p.pin.slice(0,7)}</code>`,"",esc(p.repository))}
    ${metric(path+"runs","replay","warn","Run reports","Unknown","","No execution report linked")}
    </div>
    <section class="panel">${head("Proof inventory","Registered statements grouped by module.",go(path+"properties","All claims"))}
    ${table(["Module","Claims","Source"],modules.map(m=>{
      const claims=p.properties.filter(r=>r.group===m);
      return `<tr><td>${go(path+"properties/"+m,esc(m))}</td><td>${claims.length}</td><td>${ref(claims[0].path,claims[0].path)}</td></tr>`;
    }).join(""))}
    ${note("The inventory describes selected declarations at this revision. It does not report a new proof run.")}</section>
    <section class="panel">${head("Verification boundary",esc(p.limits),ref("TRUST.md","Assumptions"))}
    <div class="pad"><h3>Reproduce locally</h3><pre>${esc(p.command)}</pre></div></section>`;
}
function registryPage(p,key,group){
  const claims=p.properties.filter(r=>!group||r.group===group);
  return title("Registered properties",esc(p.label)+" · "+claims.length+" statements",
    group?go(key+"/properties","All modules"):"")+
    (claims.length?`<div class="cards">${claims.map(r=>`<article class="panel card pad">
      <div class="row wrap">${badge(r.group,"blue")}<code>${esc(r.name)}</code></div>
      <p>${esc(r.description)}</p>
      <small>Recorded axioms · ${esc(r.axioms)}</small>
      <div class="row wrap gap">${ref(r.path+"#L"+r.line,"Statement")}
      ${ref("tests/Audit.lean#L"+r.audit_line,"Audit")}
      ${ref("STATUS.md#L"+r.status_line,"Registry")}</div></article>`).join("")}</div>`:
    empty("No statements in this selection","The requested module is not included in this project."));
}
function registrySources(p){
  return title("Source and evidence",esc(p.label)+" · repository records bundled with this snapshot.")+
    `<section class="panel pad"><h2>${esc(p.repository)}</h2>
    <p><a class="link" href="https://github.com/${p.repository}/tree/${p.pin}" target="_blank" rel="noopener">${p.pin} ${icon("out")}</a></p>
    ${ref("sources.json","Source manifest")}</section>
    <section class="panel">${head("Snapshot inputs","SHA-256 over the source files used for this inventory.")}
      ${table(["File","Digest"],Object.entries(p.hashes).map(([file,hash])=>`<tr><td>${ref(file,file)}</td><td><code>${hash}</code></td></tr>`).join(""))}</section>`;
}
const registryPages={
  overview:["Overview","grid",projectOverview],
  properties:["Properties","shield",registryPage],
  runs:["Run reports","replay",p=>title("Run reports",esc(p.label))+
    empty("Unknown · no reports connected","No coverage, region, scenario, semantic comparison or transaction replay report is bundled for this project.")],
  sources:["Sources","file",registrySources]
};
function draw(){
  // Preserve unprefixed GOAT bookmarks. A route scoped to another project
  // can only resolve to a view of that project, including missing reports.
  const parts=location.hash.slice(1).split("/");
  const key=Object.hasOwn(projects,parts[0])?parts.shift():"goat";
  const [route,filter]=parts, p=projects[key], goat=key==="goat";
  const views=goat?pages:registryPages, prefix=goat?"":key+"/";
  const page=Object.hasOwn(views,route)?route:"overview";
  $("detail").close();
  $("detail").replaceChildren();
  $("nav").innerHTML=Object.entries(views).map(([id,[name,symbol]])=>`${id==="overview"?"<small>Workspace</small>":id==="coverage"?"<small>Evidence</small>":""}
     <a href="#${prefix+id}" ${id===page?'aria-current="page"':""}>${icon(symbol)}${name}</a>`).join("");
  $("version").innerHTML=`<span class="eyebrow">Repository</span>
    <a class="link" href="${repo}/commit/${p.revision}" target="_blank" rel="noopener">${icon("commit")} <code>${p.revision.slice(0,9)}</code> ${icon("out")}</a>`;
  $("bar").innerHTML=`${icon("layers")} <select id="project" aria-label="Project">
    ${Object.entries(projects).map(([k,item])=>`<option value="${k}" ${key===k?"selected":""}>${esc(item.label)}</option>`).join("")}
    </select><strong>${icon("arrow")} ${views[page][0]}</strong><div class="flex"></div>
    <a class="pill" href="#${prefix}sources"><i class="dot" style="color:#748392"></i> Offline snapshot</a>`;
  $("project").onchange=e=>{
    const next=e.target.value;
    location.hash=next==="goat"?"overview":next+"/overview";
  };
  const render=views[page][2];
  $("main").innerHTML=goat?
    (scenarios?.control?`<div class="panel warn pad">Control run · ${esc(scenarios.control)}. These scenario results use modified inputs.</div>`:"")+render(filter):
    render(p,key,filter);
  if($("mode")){
    matching(page);
    for(const key of ["entry","mode","search"])$(key).oninput=()=>matching(page);
  }
  if($("export")) $("export").onclick=()=>{
    const link=document.createElement("a");
    link.download=key+"-"+p.revision.slice(0,8)+".json";
    link.href=URL.createObjectURL(new Blob([JSON.stringify(p,null,2)],{type:"application/json"}));
    link.click();
    setTimeout(()=>URL.revokeObjectURL(link.href),1000);
  };
  document.title=views[page][0]+" · "+p.label+" · Ziren Formal";
  window.scrollTo(0,0);
}
document.addEventListener("click",event=>{
  const button=event.target.closest("[data-open]"), node=event.target.closest("[data-node]");
  if(button)inspect(button.dataset.open);
  else if(node){
    selected=Number(node.dataset.node);
    $("graph").innerHTML=graph();
    $("graph").querySelector('[aria-pressed="true"]').focus({preventScroll:true});
  }else if(event.target.closest(".close")||event.target===$("detail"))$("detail").close();
});
document.addEventListener("keydown",e=>{
  if((e.key==="Enter"||e.key===" ") && e.target.matches("[data-node]")){
    e.preventDefault();
    e.target.dispatchEvent(new MouseEvent("click",{bubbles:true}));
  }
});
window.addEventListener("hashchange",draw);
draw();
