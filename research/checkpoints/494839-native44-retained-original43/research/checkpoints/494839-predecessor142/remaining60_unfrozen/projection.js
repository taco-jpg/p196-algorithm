function projectRemaining60(input,H){
"use strict";
const clone=x=>JSON.parse(JSON.stringify(x));
const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
const eq=(a,b)=>stable(a)===stable(b), checks=[];
const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw new Error(name);};
const pp=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const valid=p=>p&&/^[a-f0-9]{40}$/.test(p.git_blob)&&/^[a-f0-9]{64}$/.test(p.sha256)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0;
for(const [k,v] of Object.entries(input.metadata)){check("input complete text "+k,eq(H.pin(v.raw),v.pin));check("input JSON "+k,eq(JSON.parse(v.raw),v.value));}
const get=k=>input.metadata[k].value, pin=k=>input.metadata[k].pin;
const r=get("restoration"),q=get("result"),p=get("prior"),rm=get("repairs"),rp=get("repair_peer"),au=get("current_auth"),ia=get("inline_auth"),cm=get("current_manifest"),im=get("inline_manifest"),ch=get("custody");
check("218 subjects",r.subjects.length===218&&q.subjects.length===218);
check("450 old nodes",Object.keys(r.imports).length===450);
check("163 original completed invocations",q.native_invocations===163);
check("five source repair peer closed",rp.status==="PASS_FULL_SOURCE_API_STRUCTURE_ONLY_NOT_INVOKED"&&rp.checks===4167);
check("139 bounded original checks",au.object_count===139&&au.bounded_raw_gzip_decodes===139&&au.original_artifact_acquisitions===1);
check("19 inline raw decodes still pending",ia.compressed_objects.length===19&&ia.gzip_inflations===0);
const sm=new Map(r.subjects.map(x=>[x.module,x])),om=new Map(q.subjects.map((x,i)=>[x.module,{row:x,index:i}])),repaired=new Map(rm.current_sources.map(x=>[x.module,x]));
check("unique source and outcome rows",sm.size===218&&om.size===218&&repaired.size===5);
const statuses={};for(const x of q.subjects)statuses[x.status]=(statuses[x.status]||0)+1;
check("original158/5/55",eq(statuses,{OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS:158,OFFICIAL_COMPILE_FAILED:5,BLOCKED_BY_FAILED_SUBJECT:55}));
const rem=r.subjects.filter(x=>om.get(x.module).row.status!=="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"),rs=new Set(rem.map(x=>x.module)),pos=new Map(rem.map((s,i)=>[s.module,i]));
check("60 prospective subjects",rem.length===60);
check("prior exact subject order",eq(p.remaining_modules.map(x=>x.module),rem.map(x=>x.module)));
check("exact5 failed repair targets",eq([...repaired.keys()].sort(),rem.filter(s=>om.get(s.module).row.status==="OFFICIAL_COMPILE_FAILED").map(s=>s.module).sort()));
const subjects=[];
for(const old of rem){
 const {row:outcome,index}=om.get(old.module),changed=repaired.has(old.module),next=changed?pp(repaired.get(old.module)):clone(old.source);
 check("valid current source "+old.module,valid(next));
 check("original source Git "+old.module,outcome.source_git_blob===old.source.git_blob);
 if(outcome.source)check("original complete source "+old.module,eq(outcome.source,old.source));
 check("exact original imports "+old.module,eq(old.imports,r.imports[old.module]));
 for(const dep of old.imports)if(rs.has(dep))check("remaining topological edge "+old.module+" -> "+dep,pos.get(dep)<pos.get(old.module));
 if(changed){
  const full=input.sources[old.module];
  check("full repaired text "+old.module,full&&eq(H.pin(full.raw),next));
  const ns=[...full.raw.matchAll(/^namespace\s+([^\r\n]+)$/gm)].map(x=>x[1].trim());
  const imports=[...full.raw.matchAll(/^import\s+([^\r\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const prints=[...full.raw.matchAll(/^#print axioms\s+([^\r\n]+)$/gm)].map(x=>x[1].trim());
  check("exact declared namespace "+old.module,ns.length===1&&ns[0]===old.module.replace(/^P196\./,""));
  check("unchanged repaired imports "+old.module,eq(imports,old.imports));
  check("unchanged qualified print identities "+old.module,eq(prints.map(x=>x.startsWith(ns[0]+".")?x:ns[0]+"."+x),old.axiom_commands));
  check("repaired source not invoked "+old.module,repaired.get(old.module).status==="NOT_INVOKED");
 }else check("blocked source never invoked "+old.module,outcome.status==="BLOCKED_BY_FAILED_SUBJECT"&&!Object.hasOwn(outcome,"execution"));
 const reviews=changed?[pin("repair_peer")]:old.source_peer?[clone(old.source_peer)]:(old.review_keys||[]).map(k=>pp(get("z9").reviews[k].review));
 check("complete current source review bindings "+old.module,reviews.length>0&&reviews.every(valid));
 subjects.push({module:old.module,current_source:next,current_source_changed:changed,current_status:changed?"NOT_INVOKED_REPAIRED_SOURCE":"NOT_INVOKED_PREVIOUSLY_DEPENDENCY_BLOCKED",current_source_reviews:reviews,original_subject_record:clone(old),original_result_subject_index:index,original_result_record:clone(outcome),imports:clone(old.imports),axiom_commands:clone(old.axiom_commands)});
}
const seen=new Set(),visiting=new Set(),order=[],external=new Set();
function visit(m){
 if(!Object.hasOwn(r.imports,m)){external.add(m);check("declared external "+m,["Std","Lean.Elab.ElabRules"].includes(m));return;}
 if(seen.has(m))return;check("acyclic node "+m,!visiting.has(m));visiting.add(m);
 for(const d of r.imports[m])visit(d);visiting.delete(m);seen.add(m);order.push(m);
}
for(const s of rem)visit(s.module);
const successes=r.subjects.filter(s=>seen.has(s.module)&&om.get(s.module).row.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"),older=order.filter(m=>!sm.has(m));
check("449 reachable nodes",seen.size===449);check("157 reused successes",successes.length===157);check("232 older originals",older.length===232);
check("prior projected successful set",eq(successes.map(s=>s.module).sort(),[...p.reused_successes].sort()));
check("prior projected older set",eq([...older].sort(),[...p.older_original_dependencies].sort()));
const excluded=r.subjects.filter(s=>!seen.has(s.module)&&om.get(s.module).row.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS").map(s=>s.module);
check("only original Phase27 excluded",eq(excluded,["P196.W20ScalarT240.Terminal20TwelvePhase27Guard"]));
const oldSet=new Set([...r.foundation_bundle.selected,...r.original_objects].map(s=>s.module));
check("all112+120 older originals retained",oldSet.size===232&&older.every(m=>oldSet.has(m))&&r.foundation_bundle.selected.length===112&&r.original_objects.length===120);
const am=new Map(au.completed_objects.map((x,i)=>[x.module,{row:x,index:i}])),ilm=new Map(ia.compressed_objects.map((x,i)=>[x.module,{row:x,index:i}]));
const currentRows=[],inlineRows=[];
for(const s of successes){
 const {row:out,index}=om.get(s.module);
 check("reused exact source "+s.module,eq(s.source,out.source));
 check("reused exact retained object "+s.module,valid(out.object)&&eq(out.object,out.retained_original_object));
 check("reused successful execution "+s.module,out.execution.returncode===0&&out.execution.termination===null);
 check("reused complete print identities "+s.module,eq(out.axioms.map(x=>x.declaration),s.axiom_commands));
 const c=am.get(s.module),i=ilm.get(s.module);check("one custody origin "+s.module,!!c!==!!i);
 let transport;
 if(c){
  const x=c.row;
  check("current custody source "+s.module,eq(x.source,out.source));
  check("current custody raw identity "+s.module,eq(x.original_object,out.object));
  check("current exact cost "+s.module,eq(x.execution,out.execution));
  check("current exact audits "+s.module,eq(x.original_axioms,out.axioms));
  check("current bounded raw verification "+s.module,x.bounded_gzip_verified===true&&x.raw_object_identity_verified===true&&x.raw_object_installed===false);
  check("current envelope and gzip pins "+s.module,valid(x.original_envelope)&&valid(x.compressed));
  const matches=cm.files.filter(f=>f.path===x.publication_path);
  check("one current committed envelope "+s.module,matches.length===1&&eq(pp(matches[0]),pp(x.original_envelope)));
  transport={kind:"retained_original_json_gzip_envelope",commit:ch.permanent.commit,path:ch.permanent.owned_prefix+"/"+x.publication_path,pin:clone(x.original_envelope),compressed:clone(x.compressed),authentication:pin("current_auth"),authentication_record_index:c.index,prior_bounded_raw_identity_verification:"COMPLETE_HOSTED_ONCE",before_installation:"Authenticate exact retained envelope and compressed bytes, bounded gzip decode, and original raw size/SHA256/Git identity before installation. No source compilation."};
 }else{
  const x=i.row;
  check("inline custody source "+s.module,eq(x.source,out.source));
  check("inline custody raw identity "+s.module,eq(x.original_object,out.object));
  check("inline bounded decode pending "+s.module,x.raw_decode==="PENDING_REQUIRED_BEFORE_INSTALLATION");
  check("inline envelope and gzip pins "+s.module,valid(x.envelope)&&valid(x.pin));
  const matches=im.files.filter(f=>f.git_blob===x.envelope.git_blob&&f.path.endsWith(".ORIGINAL_OBJECT.json"));
  check("one inline committed envelope "+s.module,matches.length===1&&eq(pp(matches[0]),pp(x.envelope)));
  const emitted=out.retained_log_copies.filter(v=>v.kind==="original_object_envelope");
  check("original inline emission exact "+s.module,emitted.length===1&&emitted[0].log_emitted===true&&eq(emitted[0].whole,x.envelope));
  transport={kind:"retained_original_json_gzip_envelope",commit:ch.prior_inline.permanent_commit,path:im.owned_prefix+"/"+matches[0].path,pin:clone(x.envelope),compressed:clone(x.pin),authentication:pin("inline_auth"),authentication_record_index:i.index,prior_bounded_raw_identity_verification:"PENDING_REQUIRED_BEFORE_INSTALLATION",before_installation:"Authenticate exact retained envelope and compressed bytes, perform the first bounded gzip decode, and check original raw size/SHA256/Git identity before installation. No source compilation."};
 }
 const row={module:s.module,original_result_subject_index:index,original_result_record:clone(out),original_subject_record:clone(s),qualification:"ORIGINAL_OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS_NO_CANONICAL_ADOPTION",transport};
 (c?currentRows:inlineRows).push(row);
}
check("138 current plus19 inline",currentRows.length===138&&inlineRows.length===19);
const active=new Set(get("active103").subjects.map(x=>x.module)),future=new Set(get("actual31").subjects.map(x=>x.module));
check("remaining subjects disjoint active103",subjects.every(x=>!active.has(x.module)));
check("remaining subjects disjoint future210",subjects.every(x=>!future.has(x.module)));
check("remaining closure disjoint active103 subjects",order.every(m=>!active.has(m)));
check("remaining closure disjoint future210 subjects",order.every(m=>!future.has(m)));
const prints=subjects.reduce((n,s)=>n+s.axiom_commands.length,0);check("151 planned prints",prints===151);
const counts={subjects:60,failed:5,blocked:55,older_originals:232,foundation_originals:112,qualified_originals:120,reused_native218_originals:157,current_custody_originals:138,inline_custody_originals:19,total_originals:389,total_repository_nodes:449,planned_axiom_commands:151};
const sourceInventory={schema:"p196-native218-remaining60-reviewed-source-inventory-v1",status:"PLANNING_ONLY_UNFROZEN_NO_EXECUTION",ready:false,repository:"taco-jpg/p196-algorithm",prior_projection:pin("prior"),original_restoration:pin("restoration"),original_result:pin("result"),repair_manifest:pin("repairs"),independent_repair_peer:pin("repair_peer"),counts,subjects,qualification:"Read-only prospective scope. No controller, workflow, fixture result, native invocation, original installation or activation is created. Preserve all original failures and blocking records. The current five repairs and55 unchanged blocked sources have no new invocation."};
const inherited={schema:"p196-native218-remaining60-inherited-originals-v1",status:"PLANNING_ONLY_UNFROZEN_NO_EXECUTION",basis:pin("restoration"),foundation_bundle:clone(r.foundation_bundle),original_objects:clone(r.original_objects),prior_official:clone(r.prior_official),official_success_authentication_basis:clone(r.official_success_authentication_basis),selected_official_modules:clone(r.selected_official_modules),completed_official_originals:clone(r.completed_official_originals),completed_official_originals_pin:clone(r.completed_official_originals_pin),limits:clone(r.limits),counts:{foundation:112,qualified_originals:120,total:232},qualification:"All original source/object/cost/history/distribution and acceptance records are preserved byte-for-value. No source rebuild, replay, canonical or ledger adoption."};
check("inherited complete foundation preservation",eq(inherited.foundation_bundle,r.foundation_bundle));
check("inherited complete qualified120 preservation",eq(inherited.original_objects,r.original_objects));
check("inherited complete history/authenticators",eq(inherited.prior_official,r.prior_official)&&eq(inherited.completed_official_originals,r.completed_official_originals));
const graph={schema:"p196-native218-remaining60-import-graph-v1",status:"PLANNING_ONLY_UNFROZEN_NO_EXECUTION",basis:pin("restoration"),counts,build_order:subjects.map(s=>s.module),full_repository_order:order,imports:Object.fromEntries(order.map(m=>[m,clone(r.imports[m])])),external:[...external].sort(),excluded_successful_subjects:excluded,overlap_bases:{active103:pin("active103"),actual31:pin("actual31")},overlapping_subjects:{active103:[],actual31:[]}};
const common={schema:"p196-native218-remaining60-reused-originals-v1",status:"PLANNING_ONLY_EXACT_CUSTODY_LOCATORS_NO_INSTALLATION",original_result:pin("result"),original_restoration:pin("restoration"),complete_selected139_custody:pin("custody"),canonical_acceptance:false,ledger_adoption:false,source_rebuilds:0,proof_replays:0};
const currentOriginals={...common,origin:"selected139_permanent_custody",origin_commit:ch.permanent.commit,origin_manifest:pin("current_manifest"),authentication:pin("current_auth"),count:138,records:currentRows};
const inlineOriginals={...common,origin:"prior_inline19_permanent_custody",origin_commit:ch.prior_inline.permanent_commit,origin_manifest:pin("inline_manifest"),authentication:pin("inline_auth"),count:19,records:inlineRows};
const totals={current_envelope_bytes:currentRows.reduce((n,x)=>n+x.transport.pin.bytes,0),inline_envelope_bytes:inlineRows.reduce((n,x)=>n+x.transport.pin.bytes,0),retained_original_raw_bytes:[...currentRows,...inlineRows].reduce((n,x)=>n+x.original_result_record.object.bytes,0),maximum_envelope_bytes:Math.max(...[...currentRows,...inlineRows].map(x=>x.transport.pin.bytes)),maximum_raw_bytes:Math.max(...[...currentRows,...inlineRows].map(x=>x.original_result_record.object.bytes))};
check("inherited per-object raw cap",totals.maximum_raw_bytes<=r.limits.research_object_bytes);
const comparison={schema:"p196-native218-remaining60-readonly-author-comparison-v1",status:"PASS_METADATA_SOURCE_IDENTITIES_AND_GRAPH_ONLY_UNFROZEN",inputs:Object.fromEntries(Object.entries(input.metadata).map(([k,v])=>[k,v.pin])),corrected_full_source_reads:Object.fromEntries(Object.entries(input.sources).map(([k,v])=>[k,v.pin])),checks,check_count:checks.length,failures:checks.filter(x=>!x.pass),counts,transport_totals:totals,execution:{metadata_projection_only:true,source_edits:0,Lean_invocations:0,proof_replays:0,model_evaluations:0,payload_reads:0,gzip_decodes:0,original_action_log_requests:0,original_action_artifact_requests:0,fixture_invocations:0,ref_mutations:0}};
return {sourceInventory,inherited,currentOriginals,inlineOriginals,graph,comparison};
}
