"use strict";
const $ = id => document.getElementById(id);
const bundle = JSON.parse($("report").textContent);
const {projects, components, revision} = bundle;
const repo = "https://github.com/"+bundle.repository;
let prefix="", inspect=()=>{}, graph=()=>"", selectNode=()=>{};
const compact=matchMedia("(max-width: 620px)");
const count = (list, test) => list.filter(test).length;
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
const go = (page,title) => `<a class="link" href="#${prefix+page}">${title} ${icon("arrow")}</a>`;
const ref = (path,title) => `<a class="link" target="_blank" rel="noopener noreferrer" href="${repo}/blob/${revision}/${esc(path)}">${esc(title)} ${icon("out")}</a>`;
const badge = (text,tone="") => `<span class="pill ${esc(tone)}">${esc(text)}</span>`;
const tags = s => badge(s, ({witness:"good",covered:"good",infeasible:"purple",unknown:"warn",missing:"warn",violation:"bad",conflict:"bad"})[s]);
const head = (title,description,action="")=>`<div class="head"><div><h2>${title}</h2>${description?`<p>${description}</p>`:""}</div>${action}</div>`;
const title = (t,sub,action="") => `<div class="row spread title gap"><div><h1>${t}</h1><p>${sub}</p></div>${action}</div>`;
const empty = (t,desc) => `<div class="panel empty"><h2>${t}</h2><p>${desc}</p></div>`;
const note = t => `<div class="hint">${t}</div>`;
const table = (names,body) => `<div class="scroll"><table><thead><tr>${names.map(n=>`<th>${n}</th>`).join("")}</tr></thead><tbody>${body}</tbody></table></div>`;
const tr = (key,cells) => `<tr data-open="${esc(key)}">${cells.map((x,i)=>`<td>${i?x:`<button data-open="${esc(key)}">${x}</button>`}</td>`).join("")}<td class="arrow">${icon("arrow")}</td></tr>`;
const metric = (href,i,tone,label,value,suffix,desc) =>
  `<a href="#${prefix+href}" class="metric"><div class="row spread"><span class="name">${label}</span><span class="mark ${tone}">${icon(i)}</span></div>
  <div class="value"><b>${value}</b><span class="suffix">${suffix}</span></div><small>${desc}</small></a>`;

// The producer supplies all domain labels, links and topology. Table indices
// refer to program order and then region order within each program.
function execution(p){
  const evidence=p.evidence, region=evidence.regions.data;
  const {topology,links,catalog}=region;
  const {nodes,edges}=topology;
  let selected=topology.selected;
  const data={models:evidence.models?.data?.items,regions:catalog};
  const coverage=evidence.coverage?.data?.rows||[], replay=evidence.replay?.data;
  const diff=evidence.comparison?.data, scenarios=evidence.scenarios?.data;
  const link=(name,title)=>links[name]?ref(links[name],title):"";
  const programs = data.regions.programs;
  const rows = programs.flatMap(p => p.regions.map((r, index) => ({
    ...r, entry:p.entry, index, ops:p.ops,
    spec: scenarios?.regions.find(x=>x.entry===p.entry && x.index===index)
  })));
  const guards = coverage.flatMap(g => ["pass","fail"].map(side=>({
    base:g[side]>0, current:g[side]+g[side==="pass"?"addedPass":"addedFail"]>0
  })));
  const total = count(guards, g=>g.current), initial = count(guards, g=>g.base);
  function graph(){
    const points=new Set(edges.flatMap(e=>[e.a,e.b]));
    if(!points.size)return empty("No committed samples","This search has no recorded transitions.");
    const mode=compact.matches?"compact":"wide";
    const width=i=>Number(nodes[i].width);
    const paths=edges.map(edge=>{
      const {d,x,y}=edge[mode];
      return `<path d="${esc(d)}" fill="none" stroke="#72948f" stroke-width="1.6" marker-end="url(#tip)"/><text x="${Number(x)}" y="${Number(y)}" text-anchor="middle" font-size="10.8" fill="#526d76">${esc(edge.label)}</text>`;
    }).join("");
    const controls=nodes.map((node,i)=>{
      const name=esc(node.name),[x,y]=node[mode].map(Number);
      if(!points.has(i))return "";
      const chosen=selected===i;
      return `<g data-node="${i}" tabindex="0" role="button" aria-label="${name}" aria-pressed="${chosen}">
      ${chosen?`<rect x="${x-width(i)/2-4}" y="${y-23}" width="${width(i)+8}" height="46" rx="13" fill="#ceeae3"/>`:""}
      <rect x="${x-width(i)/2}" y="${y-19}" width="${width(i)}" height="38" rx="9" stroke="${chosen?"#08775f":"#b8cecc"}" fill="${chosen?"#07816a":"#fff"}"/>
      <circle cx="${x-width(i)/2+14}" cy="${y}" r="3.6" fill="${chosen?"#aaf2d4":"#19af91"}"/>
      <text x="${x+7}" y="${y+4}" text-anchor="middle" font-size="12.2" font-weight="600" fill="${chosen?"#fff":"#254347"}">${name}</text></g>`;
    }).join("");

    return `<div class="map"><svg role="group" aria-label="Committed transitions from representative samples" viewBox="${esc(topology.viewBox[mode])}">
    <defs><marker id="tip" markerWidth="6" markerHeight="6" refX="5" refY="3" orient="auto"><path d="M0 0 6 3 0 6Z" fill="#72948f"/></marker></defs>
    ${paths}${controls}</svg></div>
    <div class="mapfoot row spread"><div><h3>${esc(nodes[selected].name)}</h3><p>${count(edges,e=>e.b===selected)} incoming · ${count(edges,e=>e.a===selected)} outgoing transitions</p></div>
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
        return `<a href="#${prefix}regions/${key}" class="row"><span class="dot" style="color:${c}"></span><span class="flex">${t}</span><b>${n}</b><small>${Math.round(n/rows.length*100)}%</small></a>`;
      }).join("")}</div></section>`;
  }
  function overview(){
    const seen=count(rows,r=>r.status==="witness");
    const gaps=scenarios?.summary;
    return title("Verification overview",esc(p.project.scope),`<button class="action" id="export">${icon("download")} Export snapshot</button>`)+
      `<div class="metrics">
      ${metric("coverage","target","good","Guard outcomes",total," / "+guards.length,`${initial} baseline · +${total-initial} targeted`)}
      ${metric("regions","branch","purple","Reachable regions",seen," / "+rows.length,`${Number(data.regions.states)} storage projections`)}
      ${metric("scenarios","list","blue","Scenario gaps",esc(gaps?.missing??"Unknown"),"",gaps?`${Number(gaps.conflict)} conflicts · ${Number(gaps.unknown)} unknown`:"No report supplied")}
      ${metric("replay","replay","good","Local replay",replay?.result==="Match"?replay.calls.length:esc(replay?.result??"Unknown"),replay?.result==="Match"?" calls":"",replay?.result==="Match"?"All observations match":"See replay evidence")}
      </div><div class="duo">
      <section class="panel graphpanel">${head(esc(region.title)+" transitions","Committed samples grouped by storage status.",badge("Interactive","good"))}<div id="graph">${graph()}</div></section>
      ${outcomes()}</div>
      <section class="panel entries">${head("Entry points","",go("coverage","Guard coverage"))}
      ${table(["Entry point","Guard outcomes","Reachable","Excluded","Scenario gaps",""],programs.map((p,i)=>{
        const sites=coverage.filter(g=>g.entry===p.entry);
        const bars=sites.flatMap(g=>["pass","fail"].map(k=>g[k]?"base":g[k==="pass"?"addedPass":"addedFail"]?"added":"absent"));
        const scenariosForEntry=scenarios?.regions.filter(r=>r.entry===p.entry);
        return tr("entry-"+i,[`<code>${esc(p.entry)}</code>`,
          bars.length?`<div class="row"><div class="bar">${bars.map(t=>`<i class="${t}"></i>`).join("")}</div>${count(bars,t=>t!=="absent")}/${bars.length}</div>`:"No guards",
          count(p.regions,r=>r.status==="witness"),count(p.regions,r=>r.status==="infeasible"),scenariosForEntry?count(scenariosForEntry,r=>r.status==="missing"):"—"]);
      }).join(""))}
      ${note("Coverage counts both outcomes of each projected guard. Purple segments are targeted rejections. This partition is limited to the listed entries.")}</section>`;
  }

  function modelPage(){
    return title("Executable models","Source previews from the revision shown in this snapshot.") +
      data.models.map(m=>`<section class="panel">
        ${head(esc(m.title),esc(m.scope),ref(m.path,"View source"))}
        <details class="pad"><summary>Definitions</summary><pre>${esc(m.source)}</pre></details></section>`).join("");
  }
  const regionName=r=>`<code>${esc(r.entry)}</code> <span class="num">· ${Number(r.index)}</span>`;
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
      <select id="mode" aria-label="Status"><option value="">All statuses</option>${modes.map(m=>`<option ${m===value?"selected":""}>${esc(m)}</option>`).join("")}</select></div>
      <div id="results"></div>`;
  }
  function regionPage(value){
    return title("Behavior regions",`${Number(data.regions.inputs)} argument tuples per entry · search depth ${Number(data.regions.depth)} · ${Number(data.regions.states)} storage projections`,
      link("proof","Partition proof"))+
      `<section class="panel pad"><p>Witnesses are reachable in the sample world. Exclusions require a proof. A bounded search miss remains unknown.</p></section>`+
      filters(["witness","infeasible","unknown"],value);
  }
  function scenarioPage(value){
    const heading=title("Scenario discovery","Compare Given conditions and Then outcomes with the observed regions.");
    if(!scenarios) return heading+empty("Scenario coverage unknown","Supply a scenario report to analyze gaps, conflicts and outcomes. Unclassified regions are never counted as covered.");
    const s=scenarios.summary;
    const unreachable=count(scenarios.scenarios,r=>r.status==="unreachable");
    return heading+`<section class="panel pad row wrap gap">${Object.entries(s).map(([k,v])=>`<a href="#${prefix}scenarios/${esc(k)}" class="row">${tags(k)}<b>${esc(v)}</b></a>`).join("")}</section>`+
      filters(Object.keys(s),value)+
      `<section class="panel">${head("Given / When / Then",`${scenarios.scenarios.length} rules · ${unreachable} match only excluded paths.`)}
      ${table(["Rule","When","Status","Regions",""],scenarios.scenarios.map((s,i)=>tr("spec-"+i,
        [esc(s.id),esc(s.entry),tags(s.status),esc(s.indices.join(", ")||"—")])).join(""))}</section>`;
  }
  function coveragePage(){
    return title("Guard coverage",`${initial} of ${guards.length} baseline outcomes · ${total} after targeted rejections`,link("traces","Model traces"))+
      `<section class="panel">${head("Projected checks","Counts are visits in the ordinary matrix and the added prefixes.")}
      ${table(["Entry · operation","Guard","Pass","Reject","Added pass","Added reject","Setup",""],coverage.map((g,i)=>
        tr("guard-"+i,[regionName({...g,index:g.op}),esc(g.guard),Number(g.pass),Number(g.fail),Number(g.addedPass),Number(g.addedFail),
                       g.rejectionSetup==="-"?"—":badge(g.rejectionSetup,g.rejectionSetup==="calls"?"good":"warn")])).join(""))}
      ${note("Synthetic setup does not establish reachability. The measure covers only checks in the supplied projection.")}</section>`;
  }
  function diffPage(){
    const h=title("Semantic diff","Compare success, storage and events with the same inputs and evaluator.",link("matrix","Input matrix"));
    if(!diff) return h+empty("Comparison unknown","Pass a complete SemanticDiff JSON report to inspect changes.");
    const rev=x=>`<a class="link" href="${repo}/commit/${esc(x.commit)}" target="_blank" rel="noopener"><code>${esc(x.commit.slice(0,10))}</code>${icon("out")}</a>`;
    return h+`<section class="panel pad"><div class="row wrap gap">${rev(diff.base)} ${icon("diff")} ${rev(diff.candidate)}
      <span class="flex"></span>${badge(diff.compared.toLocaleString("en-US")+" comparisons","blue")}${badge(diff.differences+" changed",diff.differences?"warn":"good")}</div>
      <pre>${esc(diff.command)}</pre></section>`+
      (diff.differences?`<section class="panel">${table(["Entry","Effect","Changed fields",""],diff.conditions.map((r,i)=>tr("diff-"+i,[esc(r.entry),esc(r.effect),esc(r.changed.join(", "))])).join(""))}</section>`:
      empty("No change in the compared calls","These finite inputs include synthetic states. Agreement on them does not establish general program equivalence."))+
      `<p>${esc(evidence.comparison.message)}</p>`;
  }
  function replayPage(){
    const h=title("Offline replay","Ordered observations compared with independent predictions.",link("capture","Capture harness"));
    if(!replay) return h+empty("Replay unknown","No history was supplied. No production transactions are available in this snapshot.");
    return h+`<section class="panel">${head(esc(replay.title),replay.result==="Match"?
      esc(evidence.replay.message):
      `Stopped at index ${Number(replay.index)}. ${esc(replay.reason||"Observation mismatch")}`,
      badge(replay.result,replay.result==="Match"?"good":replay.result==="Unknown"?"warn":"bad"))}
      ${table(["Index","Call","Local block","Amount","Result","Comparison",""],replay.calls.map((r,i)=>
         tr("call-"+i,[i,esc(r.call),esc(r.block),esc(r.amount),r.actual[0]==="1"?"Commit":"Rollback",
         r.actual.every((x,j)=>x===r.expected[j])?badge("Match","good"):badge("Mismatch","bad")])).join(""))}
      ${note("The grid stops at the first difference or unsupported input. Select a call for all eight observations.")}</section>
      <details class="panel pad"><summary>Expected deployment and evidence</summary>${json(replay.binding)}${json(replay.evidence)}</details>`;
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
        ${link("program","Generated program")}
        <h3>Behavior regions</h3>${table(["Region","Path","Test outcomes"],rows.map((r,n)=>r.entry===p.entry?
        `<tr><td>${jump(r,n)}</td><td>${tags(r.status)}</td><td>${r.commit?"Commit":"Rollback"}</td></tr>`:"").join(""))}`;
    }else if(type==="node"){
      heading=nodes[i].name;
      body=`<p>${esc(topology.description)}</p>`+
        table(["From","To","Witness"],edges.filter(e=>e.a===i||e.b===i).map(e=>
          `<tr><td>${esc(nodes[e.a].name)}</td><td>${esc(nodes[e.b].name)}</td><td>${jump(rows[e.i],e.i)}</td></tr>`).join(""));
    }else if(type==="region"){
      const r=rows[i];
      heading=r.entry+" · "+r.index;
      body=`<div class="row">${tags(r.status)} ${badge(r.commit?"Commit":"Rollback")} ${tags(r.spec?.status??"unknown")}</div>
        <h3>Evaluated prefix</h3>
        ${table(["Operation","Result"],r.tests.map((ts,n)=>`<tr><td><code>${esc(r.ops[n])}</code></td>
          <td>${ts.length?ts.map(x=>x?badge("True","good"):badge("False","warn")).join(" "):"Write"}</td></tr>`).join(""))}
        ${r.spec?`<h3>Matching rules</h3><div class="row">${r.spec.matches.map(id=>`<button class="link" data-open="spec-${scenarios.scenarios.findIndex(s=>s.id===id)}">${esc(id)}</button>`).join(" ")||"None"}</div>
        ${r.spec.conflicts.length||r.spec.violations.length?json({conflicts:r.spec.conflicts,violations:r.spec.violations}):""}`:""}
        ${r.sample?`<h3>Witness</h3><p>${esc(region.arguments)}</p>
        ${json({history:r.sample.history,input:r.sample.input})}<h3>Storage projection</h3>${json({before:r.sample.before,after:r.sample.after})}`:
        `<p>${r.status==="infeasible"?"The reachable binding invariant excludes this path.":"No witness was found at the search bound."}</p>`}
        <div class="row gap">${link("proof","Reachability proof")} ${link("catalog","Region report")}</div>`;
    }else if(type==="guard"){
      const g=coverage[i];
      heading=g.entry+" · "+g.guard;
      body=`<p>Matrix and targeted visits at operation ${Number(g.op)}.</p>${json(g)}<div class="row gap">
        ${link("traces","Projected guard checks")} ${link("checks","Rollback tests")}</div>`;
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
      body=`<p>Raw units from the replay profile. Each column comes from a separate executor.</p>
        ${table(["Field","Expected","Observed"],replay.fields.map((f,n)=>
         `<tr><td>${esc(f)}</td><td><code>${esc(expected[n])}</code></td><td class="${actual[n]===expected[n]?"":"bad"}"><code>${esc(actual[n])}</code></td></tr>`).join(""))}
        ${json(meta)}<div class="row gap">${link("runner","Model runner")} ${link("comparison","Comparison")}</div>`;
    }else if(type==="diff"){
      const r=diff.conditions[i];
      heading=r.entry;
      const sample=diff.cases.find(c=>[c.entry,c.fixture,c.pegin,c.withdrawal].join("/")===r.example);
      body=`<h3>Changed conditions</h3>${json(r)}
        <h3>Reproduce</h3><pre>${esc(diff.command)} --case ${esc(r.example)}</pre>
        <h3>Representative observations</h3>${json(sample)}`;
    }else return;
    detail.innerHTML=`<div class="row spread"><span class="eyebrow">Evidence</span><button class="close" aria-label="Close">${icon("close")}</button></div>
      <div class="title"><h2>${esc(heading)}</h2></div>${body}`;
    if(!detail.open)detail.showModal();
    detail.scrollTop=0;
    detail.querySelector(".close").focus({preventScroll:true});
  }
  return {overview, models:modelPage, regions:regionPage, scenarios:scenarioPage, coverage:coveragePage,
    comparison:diffPage, replay:replayPage, inspect, graph, matching, selectNode:i=>{selected=i}};
}

const entries=Object.values(projects).sort((a,b)=>a.project.label.localeCompare(b.project.label));
const labels={properties:["Properties","shield"],models:["Models","code"],regions:["Regions","branch"],
  coverage:["Guard coverage","ring"],scenarios:["Scenarios","list"],comparison:["Semantic diff","diff"],replay:["Replay","replay"]};
const label=k=>Object.hasOwn(labels,k)?labels[k][0]:k.replaceAll("-"," ");
const colors={available:"blue",passed:"good",failed:"bad",stale:"warn",unverified:"",not_applicable:"purple"};
const status=item=>badge(item.status.replace("_"," "),colors[item.status]);
const payload=(row,cap)=>row.evidence[cap]?.data;
const claims=row=>Array.isArray(payload(row,"properties")?.items)?payload(row,"properties").items:[];
const reports=entries.flatMap(r=>Object.values(r.evidence));
const exportButton=`<button class="action" id="export">${icon("download")} Export snapshot</button>`;
const projectUrl=p=>"#p/"+p.project.id+"/overview";
const moduleIds=row=>Object.keys(row.sources);
const sourceLink=(repo,sha)=>`<a class="link" target="_blank" rel="noopener" href="https://github.com/${esc(repo)}/tree/${sha}">${esc(repo)} <code>${sha.slice(0,9)}</code>${icon("out")}</a>`;
function statusList(items){
  return Object.keys(colors).map(s=>{
    const n=count(items,x=>x.status===s);
    return n?badge(n+" "+s.replace("_"," "),colors[s]):"";
  }).join("");
}
function portfolio(){
  const n=entries.length;
  return title("Verification projects","Explore the evidence, assumptions and source revisions for each project.",exportButton)+
    `<div class="metrics">
      ${metric("projects","grid","good","Projects",n,"",count(entries,r=>r.reported_revision!==null)+" with supplied reports")}
      ${metric("components","layers","blue","Components",Object.keys(components).length,"",count(Object.keys(components),k=>count(entries,p=>moduleIds(p).includes(k))>1)+" shared across projects")}
      ${metric("evidence","shield","purple","Evidence records",count(reports,r=>r.data!==null)," / "+reports.length,"Inventories and run results")}
      ${metric("evidence","target","warn","Needs review",count(reports,r=>["failed","stale"].includes(r.status)),"",count(reports,r=>r.status==="unverified")+" unverified capabilities")}
    </div>
    <div class="project-grid">${entries.map(p=>{
      const m=p.project, items=Object.values(p.evidence);
      return `<a class="panel project-card" href="${projectUrl(p)}">
        <div class="row spread"><h2>${esc(m.label)}</h2>${icon("arrow")}</div>
        <p>${esc(m.scope)}</p><div class="row wrap">${statusList(items)||badge("No capabilities")}</div>
        <div class="card-foot row spread"><span>${moduleIds(p).length} component${moduleIds(p).length===1?"":"s"}</span>
        <span>${claims(p).length?claims(p).length+(claims(p).length===1?" property":" properties"):"View evidence"}</span></div></a>`;
    }).join("")}</div>
    ${note("Available records describe source evidence. Only an explicit run verdict counts as passed. All views use the bundled revision.")}`;
}
function componentPage(){
  return title("Components","Each component is registered once. Its source may have different versions in other components.")+
    `<section class="panel">${table(["Component","Projects","Source revisions"],Object.entries(components).map(([id,c])=>
      `<tr><td>${ref(c.path,c.label)}<code>${id}</code></td><td>${entries.filter(p=>moduleIds(p).includes(id))
        .map(p=>`<a class="link" href="${projectUrl(p)}">${esc(p.project.label)}</a>`).join("")}</td>
        <td>${Object.entries(c.sources).map(([r,s])=>sourceLink(r,s)).join("")}</td></tr>`).join(""))}</section>`;
}
function evidencePage(group=entries){
  return title("Evidence states","Each result belongs to a project, capability and source revision.")+
    `<section class="panel">${table(["Project","Capability","State","Origin"],group.flatMap(p=>
      Object.entries(p.evidence).map(([k,item])=>`<tr><td>${esc(p.project.label)}</td>
      <td><a class="link" href="#p/${p.project.id}/${k}">${esc(label(k))}</a></td><td>${status(item)}</td><td>${esc(item.origin)}</td></tr>`)).join(""))}</section>`;
}
function summary(row){
  const m=row.project, props=claims(row), modules=[...new Set(props.map(r=>r.group))];
  const sources=Object.values(row.sources).flatMap(s=>Object.entries(s));
  return title(esc(m.label),esc(m.scope),exportButton)+
    `<div class="metrics">
    ${metric(props.length?"properties":"evidence","shield","good","Properties",props.length||"—","","Selected statements")}
    ${metric("sources","layers","blue","Components",moduleIds(row).length,"","Owned and shared")}
    ${metric("sources","commit","purple","Source revisions",new Set(sources.map(x=>x.join("@"))).size,"","Component pins")}
    ${metric("evidence","list","warn","Capabilities",m.capabilities.length,"",count(Object.values(row.evidence),v=>v.data!==null)+" with evidence")}
    </div>
    ${modules.length?`<section class="panel">${head("Proof inventory","Registered statements grouped by module.",go("properties","All properties"))}
    ${table(["Module","Properties","Source"],modules.map(name=>{
      const xs=props.filter(r=>r.group===name);
      return `<tr><td>${go("properties/"+encodeURIComponent(name),esc(name))}</td><td>${xs.length}</td><td>${ref(xs[0].path,xs[0].path)}</td></tr>`;
    }).join(""))}${note("This inventory is independent of a fresh proof run.")}</section>`:""}
    <section class="panel">${head("Verification boundary",esc(m.limits),go("sources","Sources"))}
    <div class="pad"><h3>Reproduce locally</h3><pre>${esc(m.command)}</pre></div></section>
    <section class="panel">${head("Evidence",row.reported_revision?"Recorded by capability.":"Unknown · no report supplied.")}
    ${table(["Capability","Status","Scope"],Object.entries(row.evidence).map(([cap,item])=>
      `<tr><td>${go(cap,esc(label(cap)))}</td><td>${status(item)}</td><td>${esc(item.message)}</td></tr>`).join(""))}</section>`;
}
function propertyPage(row,group){
  const list=claims(row).filter(r=>!group||encodeURIComponent(r.group)===group);
  return title("Registered properties",esc(row.project.label)+" · "+list.length+" statements",group?go("properties","All modules"):"")+
    (list.length?`<div class="cards">${list.map(r=>`<article class="panel card pad">
      <div class="row wrap">${badge(r.group,"blue")}<code>${esc(r.name)}</code></div><p>${esc(r.description)}</p>
      ${r.axioms?`<small>Recorded axioms · ${esc(r.axioms)}</small>`:""}
      <div class="row wrap gap">${ref(r.path+"#L"+r.line,"Statement")}
      ${r.audit?ref(r.audit,"Audit"):""}${r.registry?ref(r.registry,"Registry"):""}</div></article>`).join("")}</div>`:
    empty("No matching statements","The requested module is outside the selected inventory."));
}
function sources(row){
  const evidence=payload(row,"properties");
  return title("Source and evidence",esc(row.project.label)+" · "+revision)+
    `<section class="panel">${table(["Component","Source revisions"],moduleIds(row).map(id=>{
      const c=components[id];
      return `<tr><td>${ref(c.path,c.label)}</td><td>${Object.entries(c.sources).map(([r,v])=>sourceLink(r,v)).join("")}</td></tr>`;
    }).join(""))}</section>
    ${evidence?.files?`<section class="panel">${table(["Artifact","Kind","Path"],evidence.files.map(([name,path,kind])=>`<tr><td>${esc(name)}</td><td>${esc(kind)}</td><td>${ref(path,path)}</td></tr>`).join(""))}</section>`:""}
    ${evidence?.hashes?`<section class="panel pad"><h2>Report fingerprints</h2><p>SHA-256 over the supplied inputs.</p>${json(evidence.hashes)}</section>`:""}
    <details class="panel pad"><summary>Reported source identity</summary>${json({revision:row.reported_revision,sources:row.reported_sources})}</details>`;
}
function raw(cap,item){
  return title(esc(label(cap)),esc(item.message),status(item))+
    (item.data?`<section class="panel pad"><h2>${esc(item.origin)}</h2>${json(item.data)}</section>`:
      empty(item.status==="unverified"?"Unknown":esc(item.status.replace("_"," ")),esc(item.origin)));
}
function draw(){
  const parts=location.hash.slice(1).split("/");
  let [route,filter]=parts, row;
  if(route==="p") {
    row=Object.hasOwn(projects,parts[1])?projects[parts[1]]:null;
    [, ,route,filter]=parts;
  }else if(!["projects","components","evidence"].includes(route) && Object.hasOwn(projects,route)){
    row=projects[route];
    [,route,filter]=parts;
  }else if(route==="overview" || Object.hasOwn(labels,route) || route==="diff" || route==="sources"){
    // Old unscoped bookmarks resolve only when there is a unique execution report.
    const candidates=entries.filter(r=>payload(r,"regions")?.topology);
    if(candidates.length===1)row=candidates[0];
  }
  prefix=row?"p/"+row.project.id+"/":"";
  const views=new Map();
  let engine;
  if(row){
    if(route==="diff")route="comparison";
    if(route==="runs")route="evidence";
    if(payload(row,"regions")?.topology && payload(row,"coverage")?.rows){
      engine=execution(row);
    }
    views.set("overview",["Overview","grid",engine?.overview||(()=>summary(row))]);
    for(const [cap,item] of Object.entries(row.evidence)){
      let render=()=>raw(cap,item);
      if(item.data && cap==="properties" && claims(row).length)render=()=>propertyPage(row,filter);
      else if(engine && Object.hasOwn(labels,cap) && engine[cap] &&
              (item.data || (item.status==="unverified" && ["comparison","scenarios","replay"].includes(cap))))render=()=>engine[cap](filter);
      views.set(cap,[label(cap),Object.hasOwn(labels,cap)?labels[cap][1]:"list",render]);
    }
    views.set("evidence",["Evidence states","list",()=>evidencePage([row])]);
    views.set("sources",["Sources","file",()=>sources(row)]);
  }else{
    views.set("projects",["All projects","grid",portfolio]);
    views.set("components",["Components","layers",componentPage]);
    views.set("evidence",["Evidence states","shield",()=>evidencePage()]);
  }
  const page=views.has(route)?route:views.keys().next().value;
  const [name,,render]=views.get(page);
  $("detail").close();
  $("detail").replaceChildren();
  $("nav").innerHTML=`<small>Workspace</small>${row?`<a href="#projects">${icon("layers")}All projects</a><small>Project</small>`:""}`+
    [...views].map(([id,[text,symbol]])=>`<a href="#${prefix+id}" ${id===page?'aria-current="page"':""}>${icon(symbol)}${esc(text)}</a>`).join("");
  $("version").innerHTML=`<span class="eyebrow">Repository</span>
    <a class="link" href="${repo}/commit/${revision}" target="_blank" rel="noopener">${icon("commit")} <code>${revision.slice(0,9)}</code> ${icon("out")}</a>`;
  $("bar").innerHTML=`${icon("layers")} <select id="project" aria-label="Project">
    <option value="">All projects</option>${entries.map(({project:m})=>`<option value="${m.id}" ${m.id===row?.project.id?"selected":""}>${esc(m.label)}</option>`).join("")}
    </select>${page==="projects"?"":`<strong>${icon("arrow")} ${esc(name)}</strong>`}<div class="flex"></div>
    <a class="pill" href="#${row?prefix+"sources":"evidence"}"><i class="dot" style="color:#748392"></i> Offline snapshot</a>`;
  $("project").onchange=e=>location.hash=e.target.value?projectUrl(projects[e.target.value]):"projects";
  const control=row && payload(row,"scenarios")?.control;
  const warning=row?.evidence[page];
  $("main").innerHTML=(control?`<div class="panel warn pad">Control run · ${esc(control)}. Inputs were modified.</div>`:"")+
    (warning?.status==="failed"?`<div class="panel bad pad">Failed · ${esc(warning.message)}</div>`:"")+render();
  if(engine){
    ({inspect,graph,selectNode}=engine);
    if($("mode")){
      engine.matching(page);
      for(const key of ["entry","mode","search"])$(key).oninput=()=>engine.matching(page);
    }
  }
  if($("export")) $("export").onclick=()=>{
    const link=document.createElement("a");
    link.download=(row?.project.id??"projects")+"-"+revision.slice(0,8)+".json";
    link.href=URL.createObjectURL(new Blob([JSON.stringify(row||bundle,null,2)],{type:"application/json"}));
    link.click();
    setTimeout(()=>URL.revokeObjectURL(link.href),1000);
  };
  document.title=name+" · "+(row?.project.label||"Ziren Formal");
  window.scrollTo(0,0);
}
compact.addEventListener("change",()=>{if($("graph"))$("graph").innerHTML=graph();});
document.addEventListener("click",event=>{
  const button=event.target.closest("[data-open]"), node=event.target.closest("[data-node]");
  if(button)inspect(button.dataset.open);
  else if(node){
    selectNode(Number(node.dataset.node));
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
