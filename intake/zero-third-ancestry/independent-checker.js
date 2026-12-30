return function verifyPreservedSnapshot(H,T,I){
 const checks=[],ok=(v,n)=>{checks.push({condition:n,pass:!!v});if(!v)throw Error(n);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),safe=p=>typeof p==="string"&&!p.startsWith("/")&&!p.split("/").some(x=>!x||x==="."||x==="..");
 const S=JSON.parse(I.selection),P=JSON.parse(I.plan),M=JSON.parse(I.manifest),A=JSON.parse(I.actual),R=JSON.parse(I.reading),O=JSON.parse(I.snapshot),L=JSON.parse(I.ledger);
 const original=new Map(O.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 const leaf=new Map(),directories=new Map();
 for(const provider of A.complete_tree_providers){
  ok(H.pin(provider.complete_utf8).git_blob===provider.identity.git_blob,"whole-provider:"+provider.path);
  const value=JSON.parse(provider.complete_utf8);ok(value.truncated===false,"complete-provider:"+provider.path);
  if(provider.recursive){
   for(const e of value.tree)if(e.type==="blob"){const path=provider.path+"/"+e.path;ok(!leaf.has(path),"unique-current-file:"+path);leaf.set(path,e);}
  }else directories.set(provider.path,value);
 }
 const operations=new Map(P.operations.map(x=>[x.path,x])),rows=new Map(M.origins.map(x=>[x.original_relative_path,x]));
 ok(original.size===663&&rows.size===663&&M.origins.length===663,"all-original-paths-once");
 ok(leaf.size===625&&operations.size===625&&P.operations.length===625,"all-current-additions-once");
 const F=JSON.parse(I.frontier),ap=JSON.parse(F.existing_alias_provider.complete_utf8);
 const existing=new Map(ap.tree.filter(e=>e.type==="blob").map(e=>[F.existing_alias_provider.path+"/"+e.path,e]));
 const counts={new_canonical_body:0,new_canonical_alias:0,existing_canonical_alias:0,inline:0},seenNew=new Set();
 for(const [path,e] of original){
  const r=rows.get(path);ok(r&&r.original_path===M.original_prefix+path,"explicit-original:"+path);
  ok(r.original_identity.git_blob===e.sha&&r.original_identity.bytes===e.size&&r.original_identity.mode===e.mode&&r.original_identity.type==="blob","literal-original-tuple:"+path);
  ok(r.original_status_preserved===true&&r.original_module_paths_preserved===true&&r.current_native_acceptance===null,"original-scope-only:"+path);
  const c=r.content;ok(Object.hasOwn(counts,c.kind),"finite-reconstruction-kind:"+path);counts[c.kind]++;
  if(c.kind==="inline"){const id=H.pin(c.complete_utf8);ok(e.size===0&&c.complete_utf8===""&&id.git_blob===e.sha&&id.sha256===c.identity.sha256,"exact-empty-original:"+path);}
  else{
   ok(safe(c.path),"safe-canonical-path:"+path);
   const v=c.kind==="existing_canonical_alias"?existing.get(c.path):leaf.get(c.path);
   ok(v&&v.mode===e.mode&&v.sha===e.sha&&v.size===e.size,"actual-reconstruction-target:"+path);
   ok(c.identity.git_blob===e.sha&&c.identity.bytes===e.size&&c.identity.mode===e.mode,"reconstruction-identity:"+path);
   if(c.kind==="new_canonical_body"){ok(!seenNew.has(c.path),"distinct-stored-body:"+path);seenNew.add(c.path);}
   if(c.kind==="new_canonical_alias")ok(operations.has(c.path),"internal-alias-is-stored:"+path);
   if(path.endsWith(".lean"))ok(c.path.endsWith(".lean.txt"),"inert-original-lean:"+path);
  }
  ok(r.snapshots.length>=1&&r.snapshots.every(x=>x.original_path===r.original_path),"separate-snapshot-membership:"+path);
 }
 ok(eq(counts,{new_canonical_body:623,new_canonical_alias:13,existing_canonical_alias:3,inline:24}),"exact-origin-partition");
 for(const [path,e]of leaf){
  const o=operations.get(path);ok(o&&o.status==="A"&&o.before===null&&o.after.sha===e.sha&&o.after.mode===e.mode&&o.after.bytes===e.size,"exact-actual-operation:"+path);
  ok(path.startsWith(S.prefix+"/")&&safe(path)&&!path.endsWith(".lean"),"subject-history-only:"+path);
  if(!o.authored)ok([...original.values()].some(v=>v.sha===e.sha&&v.mode===e.mode&&v.size===e.size),"original-body-reused:"+path);
 }
 ok(P.operations.filter(x=>x.authored).length===2,"only-guide-and-manifest-authored");
 for(const [path,v]of directories){
  const recipe=P.recipes.find(x=>x.path===path);ok(recipe&&T(H,v.tree).sha===recipe.after.sha,"actual-ancestor:"+path);
  for(const old of recipe.before?.entries||[]){
   const after=v.tree.find(x=>x.path===old.path),full=path?path+"/"+old.path:old.path;
   if(!P.recipes.some(x=>x.path===full))ok(after&&after.sha===old.sha&&after.mode===old.mode&&after.type===old.type,"unmodified-boundary:"+full);
  }
 }
 const freshCommit=JSON.parse(I.fresh_commit),freshRoot=JSON.parse(I.fresh_root);
 ok(freshCommit.sha===A.candidate.commit&&freshCommit.tree.sha===A.candidate.tree&&eq(freshCommit.parents.map(x=>x.sha),A.candidate.parents),"fresh-provider-candidate-and-parents");
 ok(freshRoot.truncated===false&&T(H,freshRoot.tree).sha===A.candidate.tree,"fresh-raw-root");
 const baseRoot=JSON.parse(F.providers.find(x=>x.path==="").complete_utf8);
 for(const name of ["lean","tools",".github","docs","reports","results","calculation","reproduction"]){
  const old=baseRoot.tree.find(x=>x.path===name),next=freshRoot.tree.find(x=>x.path===name);
  ok(old&&next&&old.sha===next.sha&&old.mode===next.mode,"literal-active-root:"+name);
 }
 const readByPath=new Map(R.records.map(x=>[x.path,x]));
 const status=JSON.parse(R.records.find(x=>x.identity.git_blob===S.semantics.status_body.git_blob).complete_utf8);
 ok(status.P196==="UNRESOLVED"&&status.ancestry_eight_modules==="ALL_EIGHT_ADMITTED","original-status-preserved");
 ok(status.latest_native.run===S.semantics.original_run.run&&status.latest_native.job===S.semantics.original_run.job&&status.latest_native.head===S.semantics.original_run.head,"original-run-identity");
 for(const wanted of S.semantics.original_admissions){
  const admission=JSON.parse(I.admissions[wanted.admission]);
  ok(H.pin(I.admissions[wanted.admission]).git_blob===wanted.admission,"whole-original-admission:"+wanted.module);
  ok(admission.module===wanted.module&&admission.source.git_blob===wanted.source&&admission.P196==="UNRESOLVED","exact-original-module-status:"+wanted.module);
  ok(status.latest_native.admissions.some(x=>x.module===wanted.module&&x.source.git_blob===wanted.source&&x.admission===wanted.admission),"current-original-status-admission:"+wanted.module);
  ok(admission.run.run_id===status.latest_native.run&&admission.run.job_id===status.latest_native.job&&admission.run.head===status.latest_native.head,"same-original-run:"+wanted.module);
  ok(admission.gates.length===3&&admission.gates.every(x=>x.exit===0)&&admission.same_object_replayed_audited===true,"original-recorded-gates:"+wanted.module);
  ok(M.origins.some(x=>x.original_identity.git_blob===wanted.admission)&&M.origins.some(x=>x.original_identity.git_blob===wanted.source),"preserved-admission-and-source:"+wanted.module);
 }
 ok(status.next.status==="SOURCE_ONLY_UNCOMPILED_REUSE_PEER_PENDING"&&status.original29.status==="SOURCE_API_PASS_UNCOMPILED"&&status.A7.E18_status==="SOURCE_ONLY_UNCOMPILED","uncompiled-successors-distinguished");
 ok(JSON.parse(readByPath.get("checkpoint267/CURRENT.json").complete_utf8).latest_native.status==="FAILED_FIRST_STRICT_COMPILE","prior-failure-not-rewritten");
 ok(readByPath.has("checkpoint265/CURRENT.json"),"earlier-failure-status-retained");
 ok(L.new_files.length===625&&new Set(L.new_files.map(x=>x.path)).size===625,"exact-ledger-addition-domain");
 for(const row of L.new_files){const o=operations.get(row.path);ok(o&&row.mode===o.after.mode&&row.blob===o.after.sha&&row.bytes===o.after.bytes&&(row.sha256??null)===(o.after.sha256??null),"exact-ledger-row:"+row.path);}
 ok(L.source_base.commit===P.base.commit&&L.source_base.tree===P.base.tree&&L.source_target.commit===A.candidate.commit&&L.source_target.tree===A.candidate.tree,"ledger-exact-current-stage");
 ok(M.current_native===null&&A.current_native===null&&A.current_python===null&&A.ref_updates===0,"no-canonical-native-transfer");
 return {schema:"p196.root-independent-cp268-preservation.v1",status:"PASS_PHYSICAL_PRESERVATION_ONLY",conditions:checks.length,checks,candidate:A.candidate,counts,added:625,modified:0,deleted:0,complete_original_paths:663,current_native:null,current_python:null,authority:null,original_Actions_requests:0};
};