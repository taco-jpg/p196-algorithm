function recordNative24Authority(d,H,ck){
 const eq=H.equal,must=(v,s)=>{ck(s,v);if(!v)throw Error(s)},m=d.prior_manifest.data,a=d.native24_adoption.data,r=d.native24_ratification.data,p=d.actual164.data,old=d.actual163.data,c=d.current1084.data,receipt=d.native24_adopter_receipt.data,history=d.native24_resolved_history.data,initial=d.native24_initial_uncertainty.data;
 for(const w of [d.actual164,d.current1084,d.native24_adoption,d.native24_ratification,d.actual163,d.current1080,d.native23_adoption,d.native23_ratification,d.native24_adopter_receipt,d.native24_resolved_history,d.native24_initial_uncertainty,d.authority_checkpoint_readback])must(eq(H.textPin(w.raw),w.pin),"Whole exact authority bytes");
 must(p.schema==="P196_ACTUAL164_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE24_PARTITION_ADOPTED","Actual164 schema/status");
 must(eq(p.retained_actual163,d.actual163.pin)&&eq(p.adoption,d.native24_adoption.pin)&&eq(p.current1084,d.current1084.pin),"Provider authority joins");
 must(p.providers.length===164&&eq(p.providers.slice(0,163),old.providers)&&eq(p.providers.slice(163),a.source_and_type_admissions),"First163 literal plus exact one admission");
 must(eq(p.counts,{prior_qualified:163,new_source_and_type_admissions:1,providers:164,total_object_bytes:84910496,new_object_bytes:302200,new_public_types:2,new_ordered_audits:2})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===84910496,"Exact admitted byte/type scope");
 must(a.schema==="P196_FINITE196_NATIVE24_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE24_PARTITION"&&eq(a.findings,[])&&a.complete_batch===true&&a.comparisons===565,"Complete Native24 actual partition");
 must(eq(a.origin,{"run_id":53205532185,"job_id":164762243534,"head":"7b8b457dc9edda294bf103de8e63022fcd429b01","stage":"8d433a92c02afb3bc942a7f12d9c14f01ffdb5ed","attempt":1,"run_number":1}),"Original Native24 successful activation origin");
 must(a.original_provider_count===163&&a.provider_count_after_admission===164&&a.new_original_object_bytes===302200&&a.provider_recompilations===0&&a.prior_provider_scopes_unchanged===true,"Original source/type scope");
 must(eq(a.prior_actual163,d.actual163.pin)&&eq(a.prior_adoption,d.native23_adoption.pin)&&eq(a.prior_held_base_safety_adoption,m.baseline.held_base_safety_adoption)&&eq(a.prior_native12_adoption,m.baseline.native12_adoption),"Separate prior authorities");
 must(eq([a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length],[1,4,3,0])&&eq(a.unresolved_sources,[])&&eq(a.no_source_entry,[]),"One admitted four consumed three rejected zero uninvoked");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","SOURCE_REJECTED","SOURCE_REJECTED"]),"Exact previous dispositions");
 for(let i=0;i<4;i++){const x=a.source_dispositions[i],t=m.build_order[i];must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&x.consumed===true,"Exact original source disposition "+i);}
 must(eq(a.consumed,a.source_dispositions)&&eq(a.consumed.map(x=>x.index),[0,1,2,3]),"Exactly all four actually entered identities");
 must(eq(a.rejected_sources,a.source_dispositions.slice(1))&&a.rejected_sources.every(x=>x.consumed===true&&x.admitted===false)&&eq(a.uninvoked,[]),"Three rejects remain consumed without provider credit; explicit empty uninvoked");
 const x=a.source_and_type_admissions[0],t=m.build_order[0];
 must(x.index===0&&x.module===t.module&&eq(x.source,t.source)&&eq(x.driver,t.public_type_audit.source)&&eq(x.source_API,t.api)&&eq(x.source_peer,t.peer)&&eq(x.imports,t.imports)&&x.public_types===2&&eq(x.ordered_source_audits,t.audits)&&eq(x.ordered_type_audits,t.public_type_audit.audits)&&eq(x.original_run,a.origin),"Exact TwoCell source complete public types and ordered audits");
 must(eq(x.object,{git_blob:"7b719e3d49d68daf07d2bec87cdb26579b14bd1a",bytes:302200,sha256:"13683613a0322d011878cbafa71ddad6017d6b3b0beeecc22fedb12ed597c023"})&&x.ordered_source_audits.length===2,"Exact original TwoCell object and audit count");
 const ids=[...new Set([...d.current1080.data.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1084_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1084"&&c.count===1084&&new Set(ids).size===1084&&eq(c.excluded_source_ids,ids)&&eq(c.prior_context,d.current1080.pin)&&c.prior_count===1080&&c.entered_native24_count===4&&eq(c.entered_native24,a.consumed)&&eq(c.native24_adoption,d.native24_adoption.pin)&&eq(c.native24_observation,a.observer_result)&&eq(c.native24_inventory,a.inventory)&&eq(c.native24_uninvoked,a.uninvoked)&&eq(c.native24_unresolved,[])&&eq(c.native24_no_source_entry,[]),"Current1084 exact actually consumed union");
 must(r.schema==="P196_FINITE196_NATIVE24_ROOT_RATIFICATION_V1"&&r.status==="ROOT_ADOPTED_ACTUAL_SOURCE_AND_COMPLETE_TYPE_RESULTS"&&eq([r.adoption,r.providers,r.current],[d.native24_adoption.pin,d.actual164.pin,d.current1084.pin]),"Exact actual Root ratification schema");
 must(eq(r.prior,{providers:d.actual163.pin,current:d.current1080.pin,adoption:d.native23_adoption.pin,ratification:d.native23_ratification.pin}),"Exact retained prior authority");
 must(eq(r.counts,{providers:164,consumed_ledger:1084,new_admitted_sources:1,new_consumed_sources:4,rejected_sources:3,uninvoked_sources:0,unresolved_sources:0,new_public_types:2,new_ordered_audits:2,new_object_bytes:302200,total_object_bytes:84910496})&&eq(r.uninvoked_sources,a.uninvoked)&&eq(r.rejected_sources,a.rejected_sources),"Exact ratified mixed admission scope");
 must(eq(r.admitted,a.source_and_type_admissions.map(x=>({module:x.module,source:x.source,object:x.object,public_types:x.public_types,printed_axioms:x.printed_axioms}))),"Exact ratified admitted type/axiom projection");
 for(const [u,v]of [["origin","origin"],["observation","observer_result"],["observer_peer","observer_peer"],["member_readback","binary_full_readback"]])must(eq(r[u],a[v]),"Exact original evidence "+u);
 must(eq(a.observer,d.prior_observer.pin)&&eq(a.observer_plan,d.prior_observer_plan.pin)&&eq(a.observer_result,d.prior_observation.pin)&&eq(a.custody,d.prior_custody.pin),"Exact adopted original observer and custody");
 must(r.original_evidence_checkpoint===a.physical_checkpoint.commit&&eq(r.original_evidence_checkpoint_readback,d.prior_physical_readback.pin)&&eq(d.prior_member_readback.pin,a.binary_full_readback)&&eq(d.prior_member_readback.data.physical_stage_readback,d.prior_physical_readback.pin)&&eq(p.binary_full_readback,{prior163:old.binary_full_readback,native24:a.binary_full_readback}),"Complete retained and current byte custody");
 must(eq(r.execution,{original_log_requests:1,actual_observer_invocations:1,complete_observer_results:1,actual_adopter_invocations:2,complete_adopter_results:2,distinct_adopter_results:1,actual_native_activations:1,publisher_invocations:1,prior_provider_or_type_replays:0,old_original_endpoint_requests:0}),"Two completed data evaluations, one distinct result, one original native/observer/log");
 must(eq(a.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1})&&a.actual_observer_invocations===1&&a.complete_results===1&&a.original_job_log_requests===1,"One awaited current complete observer");
 must(d.prior_activation_receipt.data.publisher_invocations===1&&d.prior_activation_receipt.data.actual_native_activations===1,"Exact original publication accounting");
 must(eq(a.prior_native23_observer_execution,d.native23_adoption.data.observer_execution)&&eq(a.prior_native23_ratification,d.native23_ratification.pin),"Immediate Native23 observer and ratification retained");
 for(const n of [22,21,20,19,18,17,16])must(eq(a["prior_native"+n+"_observer_execution"],d.native23_adoption.data["prior_native"+n+"_observer_execution"])&&eq(a["prior_native"+n+"_ratification"],m.baseline["native"+n+"_ratification"]),"Exact prior execution "+n);
 must(eq(a.prior_native23_publication_history,d.prior_observer_plan.data.prior_actual_authority.native23_publication_history),"Exact earlier publisher2/native1 history preserved");
 must(eq(a.prior_native16_observer_error_history,m.baseline.native16_observer_error_history),"Native16 host-error preserved");
 must(eq(r.adopter_actual_receipt,d.native24_adopter_receipt.pin)&&eq(r.adopter_host_reset_history,d.native24_resolved_history.pin)&&receipt.schema==="P196_NATIVE24_ROOT_ACTUAL_ADOPTER_RECEIPT_V1"&&receipt.status==="EXACT_REVIEWED_DATA_RESULT_RECOVERED_AND_PUBLISHED"&&eq(receipt.documents,{adoption:d.native24_adoption.pin,current:d.current1084.pin,providers:d.actual164.pin})&&eq(receipt.peer,r.adopter_peer)&&eq(receipt.recovery,d.native24_resolved_history.pin),"Exact Root adopter receipt and resolved history");
 must(eq([receipt.actual_adopter_invocations,receipt.complete_results,receipt.distinct_result_documents,receipt.actual_observer_invocations,receipt.original_job_log_requests,receipt.source_or_type_replays,receipt.native_replays,receipt.old_original_endpoint_requests],[2,2,1,1,1,0,0,0]),"Truthful exact receipt invocation counts");
 must(history.schema==="P196_NATIVE24_DATA_ADOPTER_RESET_RECOVERY_V1"&&history.status==="PRIOR_COMPLETE_RESULT_FOUND_IDENTICAL_RECOVERY_CONFIRMED"&&eq(history.initial_history,d.native24_initial_uncertainty.pin)&&eq(history.input,receipt.input)&&eq(history.result,receipt.result)&&history.result.git_blob==="52adf560edd077f817d8f015c3fed7aeeec0c63d"&&history.prior_result_whole_blob_present_before_recovery_write===true&&eq([history.total_data_builder_evaluations,history.completed_data_builder_evaluations,history.distinct_immutable_results,history.confirmed_recovery_evaluations,history.original_observer_invocations,history.original_log_requests,history.source_or_type_replays,history.observer_replays,history.native_replays],[2,2,1,1,1,1,0,0,0]),"Resolved complete result existed before recovery write");
 must(initial.schema==="P196_NATIVE24_DATA_ADOPTER_HOST_RESET_HISTORY_V1"&&initial.status==="INTERRUPTED_DATA_ONLY_SAVE_PRIOR_HELPER_ENTRY_UNOBSERVED"&&eq(initial.input,receipt.input)&&initial.prior_builder_invocations_min===0&&initial.prior_builder_invocations_max===1&&initial.prior_builder_result_returned_to_Root===false,"Initial uncertainty retained separately without alteration");
 const rb=d.authority_checkpoint_readback.data;
 must(/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&rb.commit===d.authority_checkpoint&&rb.status==="ALL_PATHS_MATCH"&&rb.mismatches===0&&Number.isSafeInteger(rb.paths)&&rb.paths>0&&rb.checks.length===rb.paths&&rb.checks.every(x=>x.matched),"Complete current authority publication");
 for(const w of [d.actual164,d.current1084,d.native24_adoption,d.native24_ratification,d.native24_adopter_receipt,d.native24_resolved_history,d.native24_initial_uncertainty])must(rb.checks.some(x=>x.sha===w.pin.git_blob&&x.matched),"Physical authority identity");
 return{adoption:a,ratification:r,providers:p,current:c,ids,receipt,history};
}
function buildNative25CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)};
 const prior=d.actual164.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[];
 must(prior.length===164&&d.current1084.data.count===1084,"Exact current authority");
 const overrides=[];

 for(const t of d.targets){
  must(["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout),"Explicit peer identity layout");
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject;
  must(t.peer&&["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected),"Final closed whole source/type peer");
  const c=d.closures[t.key],cone=at(c.data,t.closure_nodes_path);
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);must(own||p,"Closed exact current dependency "+n.module);
   const source=own?own.source.pin:p.r.source,imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):p.r.imports;
   must(equal(n.source,source)&&equal(n.imports,imports),"Current exact source/import owner "+n.module);
   if(!own&&n.object)must(equal(n.object,p.r.object),"Exact retained qualified object "+n.module);all.add(n.module);
  }
  roots.push({module:t.API.data.subject.module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,historical_API_closure:c.pin,full_current_source_cone:cone.map(n=>n.module)});
 }
 must(overrides.length===0,"Every current owner is already exact; no historical source override");
 const nodes=[...all].sort().map(module=>{
  const t=selected.get(module);
  if(t)return{module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,imports:[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),status:"SELECTED_FRESH_SOURCE_DISTINCT_PEER_CLOSED_NATIVE_PENDING",object:null};
  const {r,i}=byPrior.get(module);
  return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT164_QUALIFIED_PROVIDER",qualification:{document:d.actual164.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"Complete original provider row remains authoritative at its exact locator; no source/type scope is enlarged."};
 });
 return{schema:"P196_NATIVE25_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT164_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual164.pin,current:d.current1084.pin,adoption:d.native24_adoption.pin,ratification:d.native24_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,parent_successor:null,historical_owner_overrides:overrides,counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:nodes.filter(n=>n.object===null).length},qualification:"Original API snapshots and closure texts remain unchanged. Exact current owners are joined to actual164; selected sources remain native pending. Held BaseSafety's distinct source/type origins are preserved by its whole row.",native_invocations:0,provider_recompilations:0,source_edits:0};
}
function checkNative25Packet(d,H){
const checks=[],same=(a,b)=>H.equal(a,b),at=(o,p)=>p.reduce((x,k)=>x[k],o),ck=(name,pass)=>checks.push({name,pass:!!pass});
const ad=d.native24_adoption.data,rat=d.native24_ratification.data,pPrior=d.actual163.data,pCurrent=d.actual164.data,cur=d.current1084.data;
recordNative24Authority(d,H,ck);
for(const[name,w]of Object.entries(d.authority_documents))ck(name+" full document bytes",same(H.textPin(w.raw),w.pin));
ck("Held BaseSafety separate original source and type origins preserved",same(pCurrent.providers[129],pPrior.providers[129])&&pCurrent.providers[129].original_run.run_id===53143451248&&pCurrent.providers[129].imported_type_original_run.run_id===53157969285&&pCurrent.providers[129].source_consumption_delta===0);
const available=new Set(pCurrent.providers.map(p=>p.module)),byProvider=new Map(pCurrent.providers.map(p=>[p.module,p])),bySelected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),sdk=d.prior_manifest.data.official_sdk_modules;
ck("All164 original imports remain closed",pCurrent.providers.every(p=>p.imports.every(i=>available.has(i)||sdk.includes(i))));
for(const x of d.targets){const a=x.API.data,p=x.peer.data,module=a.subject.module,ns=a.subject.namespace||module;
 ck(module+" explicit peer identity layout",["SUBJECT","TOP_LEVEL"].includes(x.peer_identity_layout));
 const ps=x.peer_identity_layout==="TOP_LEVEL"?p:p.subject;
 for(const [kind,w] of Object.entries({source:x.source,driver:x.driver,API:x.API,peer:x.peer}))ck(module+" full "+kind+" bytes",same(H.textPin(w.raw),w.pin));
 ck(module+" exact API subject",same(a.subject.source,x.source.pin)&&same(a.subject.driver,x.driver.pin));
 ck(module+" complete source and driver texts",at(a,x.api_source_text_path)===x.source.raw&&at(a,x.api_driver_text_path)===x.driver.raw);
 ck(module+" exact closed peer",["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(p.status)&&same(at(p,x.peer_findings_check.path),x.peer_findings_check.expected)&&same(ps.source,x.source.pin)&&same(ps.driver,x.driver.pin)&&same(ps.API,x.API.pin));
 ck(module+" fresh source identity",!cur.excluded_source_ids.includes(x.source.pin.git_blob)&&!available.has(module));
 const im=[...x.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 ck(module+" topological imports",im.every(i=>available.has(i)||sdk.includes(i)));
 ck(module+" driver imports only reviewed module",same([...x.driver.raw.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[module]));
 const audits=at(a,x.api_ordered_audits_path),sa=[...x.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]),da=[...x.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
 ck(module+" exact ordered source and type audits",same(sa,audits)&&same(da,audits));
 ck(module+" no forbidden proof commands",!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|constant)\b/m.test(x.source.raw+"\n"+x.driver.raw));
 ck(module+" complete public-type terms",a.public_types.every(t=>x.public_type_text_fields.every(k=>typeof t[k]==="string"&&t[k].length>0)));
 ck(module+" no structure-field target",a.public_types.filter(t=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(t.kind)).length===0);
 for(const node of at(d.closures[x.key].data,x.closure_nodes_path)){
  const sel=bySelected.get(node.module),prior=byProvider.get(node.module);
  ck(module+" current closure "+node.module,sel?same(node.source,sel.source.pin)&&same(node.imports,[...sel.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))):!!prior&&same(node.source,prior.source)&&same(node.imports,prior.imports));
 }
 available.add(module);
}
const m=d.manifest.data,expected={copied_providers:164,copied_object_bytes:84910496,new_sources:d.targets.length,source_bytes:d.targets.reduce((n,t)=>n+t.source.pin.bytes,0),drivers:d.targets.length,driver_bytes:d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0),public_types:d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0),ordered_audits:d.targets.reduce((n,t)=>n+at(t.API.data,t.api_ordered_audits_path).length,0)};
ck("Frozen counts derive only from closed selected packets",same(m.counts,expected));
ck("Exact manifest current164 and1084",same(m.baseline.actual164,d.actual164.pin)&&same(m.baseline.native24_adoption,d.native24_adoption.pin)&&same(m.baseline.native24_ratification,d.native24_ratification.pin)&&same(m.current_consumption,{authority:d.current1084.pin,count:1084,excluded_source_ids:cur.excluded_source_ids}));
ck("Every inherited authority baseline field remains literal",Object.entries(d.prior_manifest.data.baseline).every(([k,v])=>same(m.baseline[k],v)));
ck("Fixed manifest selection is the exact requested packet order",same(m.build_order.map(t=>[t.module,t.source,t.public_type_audit.source,t.api,t.peer]),d.targets.map(t=>[t.API.data.subject.module,t.source.pin,t.driver.pin,t.API.pin,t.peer.pin])));
for(const [name,w] of Object.entries(d.primary))ck(name+" full artifact bytes",same(H.textPin(w.raw),w.pin));
for(const [name,inv] of Object.entries(d.text_inverses)){
 let f=inv.before_utf8,r=inv.after_utf8,ok=true;
 for(const e of inv.ordered_edits){if(f.slice(e.at_utf16,e.at_utf16+e.before.length)!==e.before){ok=false;break;}f=f.slice(0,e.at_utf16)+e.after+f.slice(e.at_utf16+e.before.length);}
 ck(name+" whole forward",ok&&f===inv.after_utf8&&same(H.textPin(f),inv.after));
 ok=true;for(const e of [...inv.ordered_edits].reverse()){if(r.slice(e.at_utf16,e.at_utf16+e.after.length)!==e.after){ok=false;break;}r=r.slice(0,e.at_utf16)+e.before+r.slice(e.at_utf16+e.after.length);}
 ck(name+" whole inverse",ok&&r===inv.before_utf8&&same(H.textPin(r),inv.before));
}
const funcs=s=>{const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));},oldFns=funcs(d.controller_before.raw),newFns=funcs(d.primary.controller.raw);
const changed=["write_api","activation_guard","validate_inputs","restore_qualified","main","preserve_current_evidence"];
for(const name of Object.keys(oldFns))if(!changed.includes(name))ck("Literal inherited gate "+name,oldFns[name]===newFns[name]);
ck("Exactly inherited23 and identity/authority6 functions",Object.keys(oldFns).length===29&&Object.keys(oldFns).filter(k=>oldFns[k]===newFns[k]).length===23);
const ctl=d.primary.controller.raw;
ck("Exact frozen manifest constant",ctl.includes("MANIFEST_PIN="+JSON.stringify(d.manifest.pin)));
ck("Exact frozen counts constant",ctl.includes("EXPECTED_COUNTS="+JSON.stringify(expected)));
ck("Exact current1084 constant",ctl.includes("CURRENT_CONSUMED_COUNT=1084"));
const oldLoop=oldFns.validate_inputs.slice(oldFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
const currentLoop=newFns.validate_inputs.slice(newFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
ck("Entire source and full-type intake loop byte-literal",oldLoop===currentLoop);
ck("All frozen source peer adapters exact",m.build_order.every((t,i)=>t.peer_identity_layout===d.targets[i].peer_identity_layout));
ck("Flat Root release activation guard preserved",newFns.activation_guard.includes('release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN')&&newFns.activation_guard.includes('release["workflow"] == a["workflow"] and release["peer"] == a["peer"]'));
const wf=d.primary.workflow.raw;
ck("Bootstrap exact controller pin",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
ck("Bootstrap first run and attempt",wf.includes('github.run_attempt == 1 && github.run_number == 1'));
ck("Current164 copy label",wf.includes("Copy164 exact existing objects"));
ck("Current workflow temp writer and reader",wf.includes('p196-finite196-native25-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native25-controller.py"'));
ck("Always preserve current evidence",wf.includes("if: always()")&&wf.includes("actions/upload-artifact@v4"));
const pub=d.primary.publisher.raw;
ck("Publisher flat release consumer preflight",pub.includes('Root release must satisfy the exact flat activation_guard consumer')&&pub.includes('Object.prototype.hasOwnProperty.call(release,k)'));
ck("Publisher stage parent and absent activation checks",pub.includes('x.name==="ACTIVATE.json"')&&pub.includes('stage_commit:head')&&pub.includes('parent_sha:head'));
ck("Publisher nonforced expected-head CAS",pub.includes("expected_sha:head")&&pub.includes("force:false"));
ck("Valid flat release accepted",d.flat_release_checks.flat_pass);
ck("Historical nested release rejected",d.flat_release_checks.nested_rejected);
ck("Missing release field rejected",d.flat_release_checks.missing_rejected);
ck("Wrong release workflow rejected",d.flat_release_checks.wrong_workflow_rejected);
for(const t of d.targets){for(const row of t.API.data.public_types){const ex=row.complete_imported_example||row.full_imported_example;ck(t.API.data.subject.module+" complete imported example "+row.index,typeof ex==="string"&&t.driver.raw.includes(ex));}}

ck("Complete fixed five-source selection",d.targets.length===5&&same(m.build_order.map(t=>t.source.git_blob),["e4984ca008c12ff45ba913302fcaa36e6c156449","42ae994aa147bee5ef5730fd82082eef60972294","d3261c226a98fb0c1a1a4e09a1bc4924023759e8","a9b44d775da373fc12a97b6cd97746e72bda79ff","69887b64608e4b069a988865ddf80beb6555bfc6"]));
ck("Complete twelve types and twelve audits",m.counts.public_types===12&&m.counts.ordered_audits===12&&m.counts.source_bytes===70465&&m.counts.driver_bytes===6728);
const union=[...new Set(d.targets.flatMap(t=>at(d.closures[t.key].data,t.closure_nodes_path).map(n=>n.module)))].sort(),own=d.current_parent_qualification.data;
ck("Exact whole current owner join",same(m.current_parent_qualification,d.current_parent_qualification.pin)&&same(own.nodes.map(n=>n.module),union)&&same(own.counts,{project_modules:union.length,qualified:union.filter(n=>byProvider.has(n)).length,selected_fresh:5})&&own.nodes.every(n=>n.object===null?bySelected.has(n.module):byProvider.has(n.module)));
ck("Whole current owner document exact",same(H.textPin(d.current_parent_qualification.raw),d.current_parent_qualification.pin));
ck("Complete parent qualification reconstructs from immutable scopes",same(buildNative25CurrentParentQualification(d,H),d.current_parent_qualification.data));
ck("Current API cones use exact owners without source override",same(own.historical_owner_overrides,[])&&own.parent_successor===null&&byProvider.get("P196.OriginalMotifTwoCellGrowth").source.git_blob==="2a6e81d68cf0830792e3fa01eceb6ca6070f31b2");
ck("Historical current1069 and actual155 comparisons frozen",ctl.includes('current19["count"] == 1069')&&ctl.includes('len(set(ids19)) == 1069')&&ctl.includes('len(providers20["providers"]) == 155')&&ctl.includes('sum(r["object"]["bytes"] for r in providers20["providers"]) == 82804432'));
ck("Historical current1066 and actual153 comparisons frozen",ctl.includes('current18["count"] == 1066')&&ctl.includes('len(set(ids18)) == 1066')&&ctl.includes('len(providers19["providers"]) == 153')&&ctl.includes('sum(r["object"]["bytes"] for r in providers19["providers"]) == 82245984'));
ck("Historical current1058 and actual145 comparisons frozen",ctl.includes('current17["count"] == 1058')&&ctl.includes('len(set(ids17)) == 1058')&&ctl.includes('len(providers18["providers"]) == 145')&&ctl.includes('providers18["counts"]["total_object_bytes"] == 79883880'));
ck("Historical current1053 and actual143 comparisons retained",ctl.includes('current16["count"] == 1053')&&ctl.includes('len(set(ids16)) == 1053')&&ctl.includes('len(providers17["providers"]) == 143')&&ctl.includes('providers17["counts"]["total_object_bytes"] == 79250792'));
ck("Historical Native19 zero uninvoked has no nonexistent index",!ctl.includes('adoption19["uninvoked"][0]')&&ctl.includes('ratification19["uninvoked_sources"] == []')&&ctl.includes('adoption19["uninvoked"] == adoption19["unresolved_sources"] == adoption19["no_source_entry"] == []'));
ck("Historical Native18 zero uninvoked stays literal",!ctl.includes('adoption18["uninvoked"][0]')&&ctl.includes('ratification18["uninvoked_sources"] == []'));
ck("Historical Native17 actual one-uninvoked scope retained",ctl.includes('ratification17["uninvoked_source"] == adoption17["uninvoked"][0]["source"]["git_blob"]'));
ck("Native20 explicit uninvoked consumer retained",ctl.includes('len(adoption20["uninvoked"]) == 1')&&ctl.includes('ratification20["uninvoked_sources"] == adoption20["uninvoked"]')&&ctl.includes('"c2d52d804dfb04275751cd47db49d3fdba660985" not in ids20'));
ck("Historical current1071 and actual156 comparisons frozen",ctl.includes('current20["count"] == 1071')&&ctl.includes('len(set(ids20)) == 1071')&&ctl.includes('len(providers21["providers"]) == 156')&&ctl.includes('sum(r["object"]["bytes"] for r in providers21["providers"]) == 82999824'));
ck("Native21 explicit uninvoked ActualEntry retained",ctl.includes('len(adoption21["uninvoked"]) == 1')&&ctl.includes('ratification21["uninvoked_sources"] == adoption21["uninvoked"]')&&ctl.includes('"1846e2aa5790f1e9002725ce1625bd09feff71b2" not in ids21'));
ck("Historical current1075 and actual159 comparisons frozen",ctl.includes('current21["count"] == 1075')&&ctl.includes('len(set(ids21)) == 1075')&&ctl.includes('len(providers22["providers"]) == 159')&&ctl.includes('sum(r["object"]["bytes"] for r in providers22["providers"]) == 83752408'));
ck("Native22 complete partition has zero rejected and uninvoked with no nonexistent index",!ctl.includes('adoption22["uninvoked"][0]')&&!ctl.includes('adoption22["rejected_sources"][0]')&&ctl.includes('ratification22["rejected_sources"] == ratification22["uninvoked_sources"] == []'));
ck("Historical current1078 and actual162 comparisons frozen",ctl.includes('current22["count"] == 1078')&&ctl.includes('len(set(ids22)) == 1078')&&ctl.includes('len(providers23["providers"]) == 162')&&ctl.includes('sum(r["object"]["bytes"] for r in providers23["providers"]) == 84308200'));
ck("Native23 explicit rejected and uninvoked distinction remains exact",ctl.includes('ratification23["rejected_sources"] == adoption23["rejected_sources"]')&&ctl.includes('ratification23["uninvoked_sources"] == adoption23["uninvoked"]')&&ctl.includes('"7306761cdae65e079bc0203e9b3bd061a3b507ac" not in ids23'));
const ownAuthority=ctl.slice(ctl.indexOf('    adoption24 = '),ctl.indexOf('    available = {p["module"] for p in providers}'));
ck("Complete added authority block exact",ownAuthority===d.authority_block+"\n");
for(const[name,obj]of [["adoption24",ad],["current24",cur],["providers25",pCurrent],["ratification24",rat]]){
 const fields=[...new Set([...ownAuthority.matchAll(new RegExp("\\b"+name+"\\[\"([^\"]+)\"\\]","g"))].map(m=>m[1]))];
 for(const field of fields)ck("New authority reader existing exact field "+name+"."+field,Object.prototype.hasOwnProperty.call(obj,field));
 const re=new RegExp("\\b"+name+"\\[\"([^\"]+)\"\\]\\s*(?:==|is)\\s*(\"[^\"\\n]*\"|\\d+|True|False|\\[\\])(?=\\s*(?:and|,|\\n))","g");
 for(const v of ownAuthority.matchAll(re)){const expected=v[2]==="True"?true:v[2]==="False"?false:JSON.parse(v[2]);ck("New authority exact scalar consumer "+name+"."+v[1],same(obj[v[1]],expected));}
}
const eh=d.observer_error_history.data,oldad=d.native16_adoption.data;
ck("Native16 exact host-error record retained",eh.schema==="P196_NATIVE16_ROOT_OBSERVER_HOST_ERROR_V1"&&eh.status==="UNAWAITED_ASYNC_RESULT_NOT_EVIDENCE"&&eh.first_invocation===1&&eh.native_or_original_replays===0&&same(eh.observer,oldad.observer)&&same(eh.plan,oldad.observer_plan)&&same(eh.input,oldad.observer_input));
ck("Native16 history distinct in current adoption and baseline",same(ad.prior_native16_observer_error_history,d.observer_error_history.pin)&&same(m.baseline.native16_observer_error_history,d.observer_error_history.pin)&&ad.prior_native16_observer_execution.first_invocation_completion==="NOT_ASSERTED");
ck("Runtime retains exact prior two and current one observer calls",ctl.includes('adoption16["actual_observer_invocations"] == 2')&&ctl.includes('ratification16["actual_observer_invocations"] == 2')&&ctl.includes('adoption17["actual_observer_invocations"] == 1')&&ctl.includes('"current_complete_observer_results": 1')&&ctl.includes('"prior_native16_observer_invocations": 2'));
ck("No alternate lowercase peer gate",!ctl.includes("TOP_LEVEL_LOWERCASE_API")&&ctl.includes('peer_identity["API"] == target["api"]'));
ck("All current peers use explicit subject source driver API",m.build_order.every(t=>t.peer_identity_layout==="SUBJECT"&&t.peer_findings_check.path.join(".")==="findings"&&same(t.peer_findings_check.expected,[])));
ck("Historical current1080 and actual163 comparisons frozen",ctl.includes('current23["count"] == 1080')&&ctl.includes('len(set(ids23)) == 1080')&&ctl.includes('len(providers24["providers"]) == 163')&&ctl.includes('sum(r["object"]["bytes"] for r in providers24["providers"]) == 84608296'));
ck("Current zero uninvoked requires no nonexistent array element",!ownAuthority.includes('adoption24["uninvoked"][0]')&&ad.uninvoked.length===0&&rat.counts.uninvoked_sources===0);
ck("Resolved two data evaluations one distinct result are manifest-bound",same(m.baseline.native24_adopter_actual_receipt,d.native24_adopter_receipt.pin)&&same(m.baseline.native24_adopter_resolved_history,d.native24_resolved_history.pin)&&same(m.baseline.native24_adopter_initial_uncertainty,d.native24_initial_uncertainty.pin));
ck("Runtime current qualified scope label",ctl.includes("COPIED_ACTUAL164_EXISTING_SCOPE_NO_REEXECUTION"));
const findings=checks.filter(c=>!c.pass);
return{schema:"P196_NATIVE25_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,native_invocations:0,source_or_type_compiler_invocations:0,actual_observer_invocations:0,publisher_invocations:0,ref_actions:0};
}

function reviewNative25Root(d,I,H){
 const r=checkNative25Packet(d,H),base=r.comparisons,ck=(name,pass)=>r.checks.push({name:"ROOT "+name,pass:!!pass}),eq=(n,a,b)=>ck(n,H.equal(a,b));
 for(const[n,w]of Object.entries(d.primary)){eq(n+" interface tuple",I.subject[n],w.pin);eq(n+" whole inverse output",[d.text_inverses[n].after_utf8,d.text_inverses[n].after],[w.raw,w.pin]);}
 eq("whole prior controller",[d.text_inverses.controller.before_utf8,d.text_inverses.controller.before],[d.controller_before.raw,d.controller_before.pin]);
 eq("whole prior manifest",[d.text_inverses.manifest.before_utf8,d.text_inverses.manifest.before],[d.prior_manifest.raw,d.prior_manifest.pin]);
 const E=d.text_inverses.controller.ordered_edits;
 eq("exact23 regions",E.length,23);
 eq("six lowercase identities",E.slice(0,6).map(e=>[e.before,e.after]),Array.from({length:6},()=>["native24","native25"]));
 eq("eight uppercase identities",E.slice(6,14).map(e=>[e.before,e.after]),Array.from({length:8},()=>["NATIVE24","NATIVE25"]));
 eq("copy label",E[14].after,E[14].before.replace("163","164"));
 eq("manifest constant",E[15].after,"MANIFEST_PIN="+JSON.stringify(d.primary.manifest.pin));
 const counts={copied_providers:164,copied_object_bytes:84910496,new_sources:5,source_bytes:70465,drivers:5,driver_bytes:6728,public_types:12,ordered_audits:12};
 eq("count constant",E[16].after,"EXPECTED_COUNTS="+JSON.stringify(counts));
 eq("consumed count",E[17].after,"CURRENT_CONSUMED_COUNT=1084");
 eq("historical consumed frozen",E[18].after,E[18].before.replaceAll("CURRENT_CONSUMED_COUNT","1080"));
 eq("historical provider frozen",E[19].after,E[19].before.replace('EXPECTED_COUNTS["copied_providers"]',"163"));
 eq("historical object bytes",E[20].after,'sum(r["object"]["bytes"] for r in providers24["providers"]) == 84608296');
 eq("exact new authority block",E[21].after,d.authority_block+"\n");
 eq("exact old authority extent",E[21].before,'    require(current23["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and\n        m["current_consumption"]["authority"] == m["baseline"]["current1080"] and\n        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,\n        "Complete current1080 exclusion set")\n    providers = providers24["providers"]\n');
 eq("object label",[E[22].before,E[22].after],["COPIED_ACTUAL163_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL164_EXISTING_SCOPE_NO_REEXECUTION"]);
 const funcs=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));},old=funcs(d.controller_before.raw),now=funcs(d.primary.controller.raw);
 for(const n of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"])eq("literal inherited function "+n,now[n],old[n]);
 const loop=s=>s.slice(s.indexOf('    available = {p["module"] for p in providers}'),s.indexOf("\ndef restore_qualified"));
 eq("literal complete source/type intake",loop(d.primary.controller.raw),loop(d.controller_before.raw));
 const m=d.manifest.data,p=d.prior_manifest.data;
 for(const[k,v]of Object.entries(p.baseline))eq("retained baseline "+k,m.baseline[k],v);
 for(const k of ["runtime","sdk_provenance","limits","preservation"])eq("unchanged "+k,m[k],p[k]);
 eq("manifest counts",m.counts,counts);
 eq("CP719 authority checkpoint",d.authority_checkpoint,"5e3d3215d4c81e10dcac580332d196e6493351be");
 eq("CP719 readback",m.baseline.native24_adoption_checkpoint_readback,d.authority_checkpoint_readback.pin);
 eq("complete exclusion set",m.current_consumption,{authority:d.current1084.pin,count:1084,excluded_source_ids:d.current1084.data.excluded_source_ids});
 eq("five frozen source identities",m.build_order.map(x=>x.source.git_blob),["e4984ca008c12ff45ba913302fcaa36e6c156449","42ae994aa147bee5ef5730fd82082eef60972294","d3261c226a98fb0c1a1a4e09a1bc4924023759e8","a9b44d775da373fc12a97b6cd97746e72bda79ff","69887b64608e4b069a988865ddf80beb6555bfc6"]);
 eq("full public types",m.build_order.map(x=>x.public_type_audit.public_type_count),[2,3,2,2,3]);
 eq("complete ordered audits",m.build_order.map(x=>x.audits.length),[2,3,2,2,3]);
 for(let i=0;i<d.targets.length;i++){
  const t=d.targets[i],row=m.build_order[i];
  eq(t.key+" exact tuple",[row.source,row.public_type_audit.source,row.api,row.peer],[t.source.pin,t.driver.pin,t.API.pin,t.peer.pin]);
  eq(t.key+" full API paths",[row.api_source_text_path,row.api_driver_text_path,row.api_ordered_audits_path],[t.api_source_text_path,t.api_driver_text_path,t.api_ordered_audits_path]);
  eq(t.key+" closed peer",[row.peer_status,row.peer_identity_layout,row.peer_findings_check],[t.peer.data.status,"SUBJECT",{path:["findings"],expected:[]}]);
  eq(t.key+" all public types",row.public_type_audit.public_type_count,t.API.data.public_types.length);
 }
 eq("zero historical owner overrides",d.current_parent_qualification.data.historical_owner_overrides,[]);
 eq("no pending replacement supplier",d.current_parent_qualification.data.parent_successor,null);
 eq("exact current owner cone",d.current_parent_qualification.data.counts,{project_modules:51,qualified:46,selected_fresh:5});
 const q=d.actual164.data.providers.find(x=>x.module==="P196.OriginalMotifTwoCellGrowth");
 eq("previously admitted TwoCell exact source",q.source.git_blob,"2a6e81d68cf0830792e3fa01eceb6ca6070f31b2");
 eq("qualified TwoCell row retained",q,d.native24_adoption.data.source_and_type_admissions[0]);
 const prior=d.native24_adoption.data,execution=d.native24_ratification.data.execution;
 eq("prior mixed partition",[prior.source_and_type_admissions.length,prior.consumed.length,prior.rejected_sources.length,prior.uninvoked.length],[1,4,3,0]);
 eq("publisher/native exact",[execution.publisher_invocations,execution.actual_native_activations],[1,1]);
 eq("data-only reset accounting",[execution.actual_adopter_invocations,execution.complete_adopter_results,execution.distinct_adopter_results],[2,2,1]);
 eq("original observer/log no replay",[execution.actual_observer_invocations,execution.complete_observer_results,execution.original_log_requests,execution.prior_provider_or_type_replays,execution.old_original_endpoint_requests],[1,1,1,0,0]);
 eq("resolved history bound",m.baseline.native24_adopter_resolved_history,d.native24_resolved_history.pin);
 eq("initial uncertainty retained",m.baseline.native24_adopter_initial_uncertainty,d.native24_initial_uncertainty.pin);
 const pub=d.primary.publisher.raw;
 eq("publisher identity-only successor",pub,d.text_inverses.publisher.before_utf8.replaceAll("native24","native25").replaceAll("Native24","Native25").replaceAll("NATIVE24","NATIVE25"));
 ck("publisher parent CAS",pub.includes("expected_sha:head")&&pub.includes("force:false")&&pub.includes('status!=="ALL_PATHS_MATCH"'));
 ck("activation-only mutation",pub.includes('const entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]'));
 eq("peer consumer",I.root_peer_required,{status:"CLOSED_COMPACT_FINITE196_NATIVE25_CONTROL",subject:Object.fromEntries(Object.entries(d.primary).map(([k,w])=>[k,w.pin])),findings:[]});
 eq("activation exact counts",[I.activation_contract.source_count,I.activation_contract.full_public_type_count,I.activation_contract.ordered_audit_count],[5,12,12]);
 ck("no original retry",I.activation_contract.automatic_retry_allowed===false&&d.primary.workflow.raw.includes("github.run_attempt == 1 && github.run_number == 1"));
 r.schema="P196_NATIVE25_ROOT_CONTROL_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);r.status=r.findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS";r.independent_root_checks=r.comparisons-base;
 return r;
}
