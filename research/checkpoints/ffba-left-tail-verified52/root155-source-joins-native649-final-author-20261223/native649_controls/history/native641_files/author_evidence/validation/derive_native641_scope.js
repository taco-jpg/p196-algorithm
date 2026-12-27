(function deriveNative641(oldFiles, core, providerFiles, repairedSource, H, P) {
  const checks = [];
  const check = (name, pass, detail) => { checks.push({name, pass:!!pass, ...(detail===undefined?{}:{detail})}); };
  const oldPlan = JSON.parse(oldFiles["target_plan.json"]);
  const rootClosure = JSON.parse(providerFiles["root_authority/accepted333_closure.json"]);
  const selection = JSON.parse(providerFiles["selected333_pairs.json"]);
  const oldSelection = JSON.parse(oldFiles["provider_catalog.json"]).providers.original639;
  const accepted = new Map(core.pairs.map((p,i)=>[p.module,{...p,ordinal:i+1}]));
  const targets = JSON.parse(JSON.stringify(oldPlan.targets.slice(12)));
  const id = H.id(repairedSource);
  Object.assign(targets[0], {source_sha256:id.sha256,source_git_blob:id.git_blob,source_bytes:id.bytes});
  const targetNames = new Set(targets.map(t=>t.module));
  const facts = {};
  const prior = new Set();
  let bodies=0,audits=0,sourceBytes=0;
  targets.forEach((t,i)=>{
    const text = i===0 ? repairedSource : oldFiles[t.source_file];
    const fp=P.sourceFacts(text); facts[t.module]=fp;
    const actual=H.id(text);
    check("source_identity:"+t.module,actual.sha256===t.source_sha256&&actual.git_blob===t.source_git_blob&&actual.bytes===t.source_bytes);
    check("source_imports:"+t.module,JSON.stringify(fp.imports)===JSON.stringify(t.direct_imports));
    check("body_count:"+t.module,fp.bodies.length===t.theorem_body_count);
    check("audit_selectors:"+t.module,fp.audits.length===t.expected_audits.length&&fp.audits.every((a,j)=>t.expected_audits[j]===a||t.expected_audits[j].endsWith("."+a)));
    check("audit_public:"+t.module,fp.audits.every(a=>fp.declarations.some(d=>!d.private&&d.kind==="theorem"&&(d.name===a||a.endsWith("."+d.name)))));
    check("not_accepted:"+t.module,!accepted.has(t.module));
    check("imports_available:"+t.module,fp.imports.every(m=>!m.startsWith("P196.")||accepted.has(m)||prior.has(m)));
    check("guards_literal:"+t.module,/set_option\s+autoImplicit\s+false/.test(fp.clean)&&/set_option\s+maxHeartbeats\s+4000000/.test(fp.clean));
    if(i>0)check("literal_old_record:"+t.module,JSON.stringify(t)===JSON.stringify(oldPlan.targets[i+12])&&text===oldFiles[t.source_file]);
    bodies+=fp.bodies.length;audits+=fp.audits.length;sourceBytes+=actual.bytes;prior.add(t.module);
  });
  const reached=new Set(), active=new Set(), walk=[];
  function visit(m){
    if(!m.startsWith("P196."))return;
    if(targetNames.has(m)){for(const x of facts[m].imports)visit(x);return;}
    if(reached.has(m))return;
    if(active.has(m))throw new Error("Accepted cycle "+m);
    const p=accepted.get(m);if(!p)throw new Error("Missing import "+m);
    active.add(m);for(const d of p.imports)visit(d);active.delete(m);reached.add(m);walk.push(m);
  }
  targets.forEach(t=>t.direct_imports.forEach(visit));
  const derived=core.pairs.map((p,i)=>({...p,ordinal:i+1})).filter(p=>reached.has(p.module));
  check("scope_totals",targets.length===26&&bodies===284&&audits===171&&sourceBytes===545395,{targets:targets.length,bodies,audits,sourceBytes});
  check("closure_cardinality",derived.length===333&&selection.length===333);
  check("root_closure_exact_order",JSON.stringify(derived)===JSON.stringify(rootClosure.pairs));
  check("root_target_order",JSON.stringify(targets.map(t=>t.module))===JSON.stringify(rootClosure.target_modules));
  const oldNames=new Set(oldSelection.map(p=>p.module));
  check("old321_preserved",oldSelection.length===321&&oldSelection.every(p=>reached.has(p.module)));
  check("only_new12",derived.filter(p=>!oldNames.has(p.module)).length===12&&derived.filter(p=>!oldNames.has(p.module)).every(p=>p.ordinal>=656&&p.ordinal<=667));
  const emitted=new Set();
  selection.forEach((p,i)=>{
    const a=derived[i];
    check("pair_tuple:"+p.module,!!a&&p.module===a.module&&p.ordinal===a.ordinal&&JSON.stringify(p.imports)===JSON.stringify(a.imports)&&p.source_sha256===a.source_sha256&&p.object_sha256===a.object_sha256);
    check("pair_nested_hash:"+p.module,p.source.sha256===a.source_sha256&&p.object.sha256===a.object_sha256);
    check("pair_order:"+p.module,p.imports.every(d=>!d.startsWith("P196.")||emitted.has(d)));
    check("pair_paths:"+p.module,p.source.relative===p.module.replaceAll(".","/")+".lean"&&p.object.relative===p.module.replaceAll(".","/")+".olean"&&p.source.archive_suffix==="p196_native640_even_opening_remaining/lean/"+p.source.relative&&p.object.archive_suffix==="p196_native640_even_opening_remaining/lean/"+p.object.relative);
    check("unobserved_modes:"+p.module,["source","object"].every(k=>p[k].full_archive_member===null&&p[k].crc32===null&&p[k].archive_mode===null&&p[k].mode==="0444"));
    const old=oldSelection.find(x=>x.module===p.module);
    if(old)check("literal_old_pair_pins:"+p.module,old.ordinal===p.ordinal&&old.source.bytes===p.source.bytes&&old.object.bytes===p.object.bytes&&old.source.sha256===p.source.sha256&&old.object.sha256===p.object.sha256&&JSON.stringify(old.imports)===JSON.stringify(p.imports));
    emitted.add(p.module);
  });
  const proofBytes=selection.reduce((n,p)=>n+p.source.bytes+p.object.bytes,0);
  check("proof_byte_total",proofBytes===251339271);
  check("selected_body_total",selection.length*2+1===667);
  check("total_with_runtime",proofBytes+560416578===811755849);
  return {schema:"p196-native641-independent-import-scope-derivation/v1",status:checks.every(c=>c.pass)?"PASS_STATIC_DERIVATION":"FAILED_STATIC_DERIVATION",accepted_count:667,base_commit:"44556d6e47bb19d09c5fc9342bb044609b1ead0c",targets:targets.map((t,i)=>({position:i+1,old640_position:i+13,module:t.module,source_sha256:t.source_sha256,source_git_blob:t.source_git_blob,source_bytes:t.source_bytes,direct_imports:t.direct_imports,theorem_bodies:t.theorem_body_count,expected_audits:t.expected_audits})),counts:{targets:targets.length,theorem_bodies:bodies,audits,source_bytes:sourceBytes,accepted_pairs:derived.length,proof_files:selection.length*2,proof_bytes:proofBytes,total_opened_bodies:selection.length*2+1,total_selected_bytes:proofBytes+560416578},accepted_pairs:derived,dependency_walk:walk,checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,execution:{compiler:0,checker:0,provider:0,original:0,executor:0,ref:0}};
})