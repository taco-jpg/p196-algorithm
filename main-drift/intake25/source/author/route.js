return function(I){
 const prefix=I.subject_root,rows=[],bysha=new Map(),used=new Set();
 const short=s=>s.slice(0,12);
 const extOf=p=>[".lean.txt",".json.part",".b64.txt",".json",".log",".py",".txt"].find(e=>p.endsWith(e))??".txt";
 const slug=s=>s.replace(/^P196\./,"").replace(/\.(?:json|txt|log|py|lean|b64|gz|olean|zip)(?=\.|$)/g,"").replace(/([a-z0-9])([A-Z])/g,"$1-$2").replace(/[^A-Za-z0-9]+/g,"-").replace(/^-+|-+$/g,"").toLowerCase().slice(0,100)||"record";
 function moduleFamily(m){
  if(m.endsWith("PZeroPrehistory"))return "p-zero/prehistory";
  if(m.endsWith("PZeroAZeroGrowing"))return "p-zero/a-zero-growing-predecessor";
  if(m.endsWith("PZeroAZero"))return "p-zero/a-zero-predecessor-chain";
  if(m.endsWith("PZeroEndpoint"))return "p-zero/earlier-endpoint";
  if(m.endsWith("OuterOneZeroFixedSourceNext"))return "one-zero/fixed-source-continuation";
  if(m.endsWith("OuterOneZeroCorrelation"))return "one-zero/correlated-predecessors";
  if(m.endsWith("OneGrowingModes"))return "growing-history/incoming-modes";
  if(m.endsWith("OneGrowingContinuation"))return "growing-history/sixteen-continuation";
  if(m.endsWith("EighteenOneGrowing"))return "eighteen-return/growing-refinement";
  if(m.endsWith("EighteenTerminalReturn"))return "eighteen-return/terminal-refinement";
  if(m.endsWith("OuterContinuedDescent"))return "outer-fourteen/continued-descent";
  if(/OuterBoundary/.test(m))return "outer-fourteen/boundary-and-return";
  if(m.endsWith("TwoFourteenEighteenDescent"))return "outer-fourteen/eighteen-return";
  if(/TwoFourteenOuter/.test(m))return "outer-fourteen/ancestry-and-descent";
  return null;
 }
 function family(roles){
  if(roles.some(r=>r.startsWith("PeerOneNGCommonIndex")))return "common-nongrowing-return/additive-review";
  if(roles.some(r=>r.startsWith("PeerGrowingTerminalIndex")))return "eighteen-return/joint-growing-terminal-review";
  if(roles.some(r=>r.startsWith("PZeroEndpoint")))return "p-zero/earlier-endpoint";
  if(roles.some(r=>r.startsWith("PZero3PhysicalIndex")))return "p-zero/predecessor-chain-evidence";
  if(roles.some(r=>r.startsWith("OrbitModes")))return "growing-history/incoming-modes";
  if(roles.some(r=>r.startsWith("OrbitContinuation")))return "growing-history/sixteen-continuation";
  if(roles.some(r=>r.startsWith("OrbitGrowing")))return "eighteen-return/growing-refinement";
  if(roles.some(r=>r.startsWith("Terminal152PhysicalIndex")))return "eighteen-return/terminal-refinement";
  if(roles.some(r=>r.startsWith("Construction"))){
   if(roles.every(r=>/Correlation/.test(r)))return "one-zero/correlated-predecessors";
   if(roles.some(r=>/continuation/i.test(r))&&!roles.some(r=>/correlation/i.test(r)))return "one-zero/fixed-source-continuation";
   return "one-zero/attempt-and-reproduction-history";
  }
  if(roles.some(r=>r.startsWith("CapOuterAuthorIndex")||r.startsWith("OuterObject"))){
   for(const r of roles){const match=r.match(/P196\.[A-Za-z0-9_]+/);if(match){const f=moduleFamily(match[0]);if(f)return f;}}
   return "outer-fourteen/shared-evidence";
  }
  if(roles.some(r=>r.startsWith("CapContinued")||r==="OuterContinuedNativeReplayResult"))return "outer-fourteen/continued-descent";
  if(roles.some(r=>r.startsWith("Outer2")||r.startsWith("Outer10")))return "outer-fourteen/shared-evidence";
  if(roles.some(r=>r.startsWith("CP151")))return "publication/prior-publication";
  if(roles.includes("LIVE68"))return "publication/frozen-status";
  throw Error("unrouted role "+roles.join("|"));
 }
 const modules=new Map(I.modules.map(m=>[m.source.blob,m]));
 for(const a of I.catalog){
  const identity=I.identities[a.pin.blob];if(!identity)throw Error("missing identity");
  let path,rule,subject;
  if(a.reused_existing){path=I.reuses.find(r=>r.pin.blob===a.pin.blob).canonical_path;rule="Exact existing canonical artifact; original role aliases retained.";subject="existing";}
  else{
   const m=modules.get(a.pin.blob),ext=extOf(a.repository_path);
   subject=m?moduleFamily(m.module):family(a.roles);
   if(!subject)throw Error("missing module family");
   let category="records",filename;
   if(ext===".lean.txt"){
    category=/audit/i.test(a.roles.join("|"))&&!m?"audits":"sources";
    filename=m?m.module.replace(/^P196\./,"")+".lean.txt":slug(a.roles[0].split(":").pop().split("/").pop())+"-"+short(a.pin.blob)+ext;
   }else{
    if(ext===".b64.txt")category="opaque-objects";
    else if(ext===".json.part")category="literal-parts";
    else if(ext===".log")category="logs";
    else if(ext===".py")category="reproduction";
    filename=slug(a.roles[0].split(":").pop().split("/").pop())+"-"+short(a.pin.blob)+ext;
   }
   path=prefix+"/"+subject+"/"+category+"/"+filename;rule=m?"Exact historical current module source; complete body unchanged.":"Role- and content-qualified historical subject placement; complete body unchanged.";
  }
  if(used.has(path))throw Error("routing collision "+path);used.add(path);
  const row={original_path:a.repository_path,canonical_path:path,identity,mode:"100644",roles:a.roles,original_local_paths:a.original_paths,subject,routing_rule:rule,reuse:a.reused_existing,unchanged_complete_bytes:true};
  rows.push(row);bysha.set(identity.git_blob,row);
 }
 const netBySha=new Map(I.net.filter(o=>o.after&&!o.path.startsWith("docs/")).map(o=>[o.after.sha,o]));
 for(const v of I.versions){
  if(bysha.has(v.sha))continue;
  const current=netBySha.get(v.sha),p=current?.path??v.aliases[0].path;
  let path,subject,rule;
  if(p.startsWith(".github/")){
   const suffix=p.endsWith(".py")?".py.txt":".yml.txt";
   path=prefix+"/publication/inert-ci/"+(p.endsWith(".py")?"publish-frozen-evidence":"publication-workflow")+"-"+short(v.sha)+suffix;
   subject="publication/inert-ci";rule="Exact obsolete publication infrastructure retained as inert text outside .github; no execution or activation.";
  }else if(current&&!p.includes("/artifacts/")){
   const name=p.split("/").pop();
   path=prefix+"/publication/"+(name==="README.md"?"README-original.md":name.replace(/\.json$/,"-original.json"));
   subject="publication";rule="Literal original publication metadata; internal original coordinates remain historical.";
  }else{
   const name=p.split("/").pop(),ext=extOf(p);
   path=prefix+"/publication/history/"+(name==="README.md"?"README":slug(name))+"-"+short(v.sha)+(name==="README.md"?".md":ext);
   subject="publication/history";rule="Exact overwritten metadata version retained; original path and commit aliases are explicit.";
  }
  if(used.has(path))throw Error("routing collision "+path);used.add(path);
  const row={original_path:p,canonical_path:path,identity:I.identities[v.sha],mode:v.modes[0],roles:["original-publication-history"],original_local_paths:[],subject,routing_rule:rule,reuse:false,unchanged_complete_bytes:true};
  rows.push(row);bysha.set(v.sha,row);
 }
 for(const r of rows){
  const v=I.versions.find(v=>v.sha===r.identity.git_blob);r.original_history_aliases=v?.aliases??[];
  r.selected_current_paths=I.net.filter(o=>o.after?.sha===r.identity.git_blob&&!o.path.startsWith("docs/")).map(o=>o.path);
 }
 return {rows,counts:{distinct_input_objects:rows.length,new_literal_objects:rows.filter(r=>!r.reuse).length,exact_existing_reuses:rows.filter(r=>r.reuse).length,new_literal_bytes:rows.filter(r=>!r.reuse).reduce((n,r)=>n+r.identity.bytes,0)},module_family_map:I.modules.map(m=>({module:m.module,source:m.source,subject:moduleFamily(m.module),canonical_path:bysha.get(m.source.blob).canonical_path,public_endpoints:m.public_endpoints,native_status:m.native_status,independent_peer:m.independent_peer,canonical_adoption:m.canonical_adoption}))};
};