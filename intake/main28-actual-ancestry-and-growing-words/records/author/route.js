return function(I) {
 const need=(b,m)=>{if(!b)throw Error(m);},uniq=a=>[...new Set(a)],base=p=>p.slice(p.lastIndexOf("/")+1);
 const root="research/orbit196/nongrowth-windows/source-history/actual-ancestry-and-growing-word-restrictions";
 const trees=new Map(I.original.trees.map(t=>[t.sha,t.entries])),contexts=I.original.transitions.filter(t=>t.id.startsWith("chronological-")).map(t=>({id:t.id,...t.after}));
 const resolve=(tree,path)=>{let entries=trees.get(tree);need(entries,"missing original root "+tree);const xs=path.split("/");for(let i=0;i<xs.length;i++){const e=entries.find(e=>e.path===xs[i]);if(!e)return null;if(i===xs.length-1)return e;need(e.type==="tree","original path type");entries=trees.get(e.sha);need(entries,"missing selected original subtree "+e.sha);}return null;};
 const catalog=new Map(I.catalogue.map(x=>[x.pin.blob,x])),own=new Map(I.own_pins.map(x=>[x.git_blob,x])),mods=new Map(I.modules.map(m=>[m.source.blob,m]));
 const stages={155:"actual-ancestry",156:"source-nine-and-twelve-zero",157:"ordinary-windows-and-rejected-route",158:"later-ancestry"};
 const family={
 ElevenNine:"one-zero/eleven-nine-history",TwelveFive:"one-zero/twelve-five-exclusion",Correlation:"p-zero/a-one-correlation",CorrelatedAncestry:"p-zero/correlated-ancestry",
 TwelveZero:"one-zero/twelve-zero-history",TenSixOneModes:"one-zero/ten-six-one-predecessors",CP156TenSixOne:"one-zero/ten-six-one-predecessors",
 TenSixOneRestriction:"one-zero/ten-six-one-restriction",CP156Restriction:"one-zero/ten-six-one-restriction",
 GrowingNine:"first-hit/growing-nine-profiles",GrowingNineProfiles:"first-hit/growing-nine-profiles",ElevenNineTwo:"p-zero/eleven-nine-two-history",
 NineSixteen:"one-zero/nine-sixteen-restriction",NineSixteenRestriction:"one-zero/nine-sixteen-restriction",GrowingWindows:"first-hit/growing-windows",
 GenericCounter:"general-route/two-growth-counterexample",FirstBit:"first-hit/first-bit-recovery",Cap15:"p-zero/five-nine-eleven-continuations",Cap15Peer:"p-zero/five-nine-eleven-continuations",FiveNineEleven:"p-zero/five-nine-eleven-continuations",
 Construction22:"one-zero/nine-sixteen-continuations",Construction22Peer:"one-zero/nine-sixteen-continuations",NineSixteenContinuation:"one-zero/nine-sixteen-continuations",
 Orbit10:"first-hit/nine-eighteen-restrictions",Orbit10Peer:"first-hit/nine-eighteen-restrictions",NineEighteen:"first-hit/nine-eighteen-restrictions",
 Construction:"one-zero/shared-verification",construction:"one-zero/shared-verification",continuation:"continuation-boundaries",
 Root:"publication-and-recovery",RootFreezeHistory:"publication-and-recovery",CP154:"publication-and-recovery","CP155-publication":"publication-and-recovery",CP156:"publication-and-recovery",CP157OriginalPublication:"publication-and-recovery",publication:"publication-and-recovery"
 };
 const chooseFamily=(roles,m)=>{
  if(m)return family[m.label];
  const fs=uniq(roles.map(r=>{const xs=r.split(":");if(xs[0]==="pending")return xs[1]==="Cap"?family.Cap15:xs[1]==="Construction"?family.Construction22:xs[1]==="Orbit"?family.Orbit10:null;return family[xs[0]];}).filter(Boolean));
  if(!fs.length)return "publication-and-recovery";
  if(fs.length===1)return fs[0];
  const scientific=fs.filter(f=>!["publication-and-recovery","continuation-boundaries"].includes(f));if(scientific.length===1)return scientific[0];
  const chosen=scientific.length?scientific:fs,heads=uniq(chosen.map(x=>x.split("/")[0]));
  return heads.length===1&&["p-zero","one-zero","first-hit"].includes(heads[0])?heads[0]+"/shared-source-context":"shared-source-context";
 };
 const existing=new Map(I.selected_reuses.map(x=>[x.identity.git_blob,x]));
 const rows=I.versions.map((v,index)=>{
  const cat=catalog.get(v.sha),read=own.get(v.sha),m=mods.get(v.sha);
  need(read||cat,"no complete SHA expectation "+v.sha);
  const identity={git_blob:v.sha,bytes:v.bytes,sha256:read?.sha256||cat.pin.sha256};need((read?.bytes??cat.pin.bytes)===v.bytes,"bytes");
  if(read&&cat)need(read.sha256===cat.pin.sha256,"literal/catalog mismatch");
  const observations=cat?.observations||[],roles=uniq(observations.flatMap(o=>o.roles||[])).sort();
  const occurrences=v.paths.slice().sort().map(path=>({path,mode:v.mode,identity,contexts:contexts.filter(c=>{const e=resolve(c.tree,path);return e?.sha===v.sha&&e.mode===v.mode&&e.size===v.bytes;}).map(c=>c.commit)}));
  need(occurrences.every(o=>o.contexts.length>0),"unplaced original version");
  const tip=I.original.scope.original_tip.commit;
  const originCandidates=occurrences.flatMap(o=>o.contexts.map(commit=>({commit,tree:contexts.find(c=>c.commit===commit).tree,path:o.path,mode:v.mode,git_blob:v.sha,bytes:v.bytes})));
  originCandidates.sort((a,b)=>(a.commit===tip?0:1)-(b.commit===tip?0:1)||(a.path.startsWith(".github/")?1:0)-(b.path.startsWith(".github/")?1:0)||contexts.findIndex(c=>c.commit===a.commit)-contexts.findIndex(c=>c.commit===b.commit)||a.path.localeCompare(b.path));
  const selected_origin=originCandidates[0],subject=chooseFamily(roles,m),reuse=existing.get(v.sha);
  let rel,classification,rule;
  if(reuse){rel=reuse.path;classification="exact-existing-canonical-reuse";rule="Reuse the exact existing typed leaf; add no duplicate.";}
  else{
   const failure=occurrences.find(o=>/\/publication_failure00[12]\//.test(o.path));
   const cpMatch=(failure?.path||selected_origin.path).match(/checkpoint(15[5-8])(?:_continuation|[.-])/),cp=cpMatch?Number(cpMatch[1]):null;
   if(failure){const n=failure.path.match(/publication_failure(00[12])/)[1],fn=base(failure.path);rel="publication/"+stages[cp]+"/failed-"+n+"/"+v.sha+"-"+fn+(/\.(json|md|py|ya?ml)$/.test(fn)?".txt":"");classification="historical-publication-failure";rule="Keep the complete failed-publication body inert and literal.";}
   else if(v.paths.some(p=>p.startsWith(".github/"))){const p=v.paths.find(p=>p.startsWith(".github/")),n=p.match(/checkpoint(15[5-8])/)[1];rel="publication/"+stages[n]+"/infrastructure/"+base(p)+"."+v.sha.slice(0,12)+".txt";classification="inert-publication-infrastructure";rule="Archive the exact original script/workflow as text; do not activate legacy CI.";}
   else if(cp&&!selected_origin.path.includes("/artifacts/")){rel="publication/"+stages[cp]+"/frozen-metadata/"+v.sha+"-"+base(selected_origin.path)+(/\.(json|md|py|ya?ml)$/.test(base(selected_origin.path))?".txt":"");classification="historical-publisher-metadata";rule="Retain complete original metadata and all overwritten versions under their identities.";}
   else if(m){rel=subject+"/sources/"+m.module+".lean.txt";classification="historical-defining-source";rule="Place the exact selected defining source next to its subject evidence; no active Lean admission.";}
   else{
    const fn=base(selected_origin.path),fmt=observations[0]?.format||"";
    if(fmt===".lean.txt"||fn.endsWith(".lean.txt")){rel=subject+"/source-variants/"+v.sha+".lean.txt";classification="historical-source-context";}
    else if(fn.endsWith(".b64")){rel=subject+"/opaque-object-parts/"+fn;classification="opaque-historical-object-part";}
    else if(/\.(py|js)$/.test(fn)){rel=subject+"/reproduction/"+fn+".txt";classification="inert-historical-reproduction";}
    else if(fn.endsWith(".log")){rel=subject+"/verification/"+fn;classification="historical-verification-log";}
    else{rel=subject+"/evidence/"+fn;classification="historical-subject-evidence";}
    rule="Deduplicate complete literal identity across all original paths and roles; restore original paths only in a separate historical workspace.";
   }
   rel=root+"/"+rel;
  }
  return {index,canonical_path:rel,mode:v.mode,identity,subject,classification,reuse:!!reuse,selected_origin,original_occurrences:occurrences,original_roles:roles,publisher_rows:observations.map(o=>({catalog_blob:o.catalog_blob,repository_path:o.repository_path,pin:o.pin,reused_existing:o.reused_existing,original_paths:o.original_paths})),sha256_basis:read?"fresh-complete-literal-body":"authenticated-complete-publisher-metadata-expectation",unchanged_complete_bytes:true,routing_rule:rule};
 });
 need(rows.length===923&&new Set(rows.map(r=>r.canonical_path)).size===923,"exact routing domain");
 const snapshots=contexts.map(c=>({...c,memberships:rows.flatMap((r,ri)=>r.original_occurrences.map((o,oi)=>o.contexts.includes(c.commit)?[ri,oi]:null).filter(Boolean))}));
 const generated=new Map();
 for(const o of I.original.ops.filter(o=>o.transition.startsWith("chronological-")&&o.path.startsWith("docs/"))){
  for(const side of ["before","after"]){const t=o[side];if(!t)continue;const k=o.path+"\0"+t.sha;let r=generated.get(k);if(!r){r={path:o.path,mode:t.mode,git_blob:t.sha,bytes:t.bytes,sha256:null,source_occurrences:[],disposition:"Preserved by exact original commit ancestry; defer current generated output to the final map-bound documentation step."};generated.set(k,r);}r.source_occurrences.push({transition:o.transition,side});}
 }
 const current_modules=I.modules.map(m=>({historical_checkpoint:m.checkpoint,logical_metadata_blob:m.logical_blob,label:m.label,module:m.module,canonical_source:rows.find(r=>r.identity.git_blob===m.source.blob).canonical_path,source:m.source,historical_native_gate:m.native_gate||m.gate,historical_peer:m.independent_peer||m.peer,historical_physical_index:m.physical_index||m.index,historical_status:m.status,endpoints:m.endpoints,endpoint_count:m.endpoints.length,classification:m.classification||"ACTUAL196_NECESSARY_RESTRICTIONS",proof_scope:m.proof_scope||null,active_canonical_admission:false,current_compilation:null,current_replay:null}));
 const prior_context_reuses=I.prior_reuses.map(r=>({identity:{git_blob:r.original.pin.blob,bytes:r.original.pin.bytes,sha256:r.original.pin.sha256},mode:r.canonical[0].mode||"100644",canonical_path:r.canonical[0].canonical_path,original_catalog_rows:r.original.observations.map(o=>({catalog_blob:o.catalog_blob,repository_path:o.repository_path,roles:o.roles,pin:o.pin})),current_base:I.original.scope.canonical_base,body_hash_basis:"Exact accepted prior custody and authenticated current catalog expectation; no new whole-body SHA256 read claimed."}));
 const counts={selected_original_identities:rows.length,selected_literal_bytes:rows.reduce((n,r)=>n+r.identity.bytes,0),new_literal_bodies:rows.filter(r=>!r.reuse).length,new_literal_bytes:rows.filter(r=>!r.reuse).reduce((n,r)=>n+r.identity.bytes,0),existing_selected_reuses:rows.filter(r=>r.reuse).length,prior_context_reuses:prior_context_reuses.length,original_contexts:snapshots.length,original_memberships:snapshots.reduce((n,x)=>n+x.memberships.length,0),current_historical_modules:current_modules.length,historical_endpoint_count:current_modules.reduce((n,m)=>n+m.endpoint_count,0),generated_paths:new Set([...generated.values()].map(x=>x.path)).size,generated_versions:generated.size,fresh_complete_body_reads:I.own_pins.length,fresh_complete_body_bytes:I.own_pins.reduce((n,p)=>n+p.bytes,0),publisher_expected_only:rows.filter(r=>r.sha256_basis!=="fresh-complete-literal-body").length};
 return {schema:"p196-main28-mathematical-source-history-map-v1",scope:I.original.scope,source_dag:I.original.dag,root,counts,rows,original_contexts:snapshots,prior_context_reuses,current_modules,direct_import_reconstruction:I.direct_imports,generated_history:[...generated.values()],qualifications:I.qualifications,canonical_actual:null,current_native_acceptance:null};
};