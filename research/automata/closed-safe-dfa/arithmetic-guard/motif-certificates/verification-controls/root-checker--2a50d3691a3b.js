function recordNative23Authority(d,H,ck){
 const eq=H.equal,must=(v,s)=>{ck(s,v);if(!v)throw Error(s)},m=d.prior_manifest.data,a=d.native23_adoption.data,r=d.native23_ratification.data,p=d.actual163.data,old=d.actual162.data,c=d.current1080.data;
 for(const w of [d.actual163,d.current1080,d.native23_adoption,d.native23_ratification,d.actual162,d.current1078,d.native22_adoption,d.native22_ratification,d.authority_checkpoint_readback])must(eq(H.textPin(w.raw),w.pin),"Whole exact authority bytes");
 must(p.schema==="P196_ACTUAL163_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE23_PARTITION_ADOPTED","Actual163 schema/status");
 must(eq(p.retained_actual162,d.actual162.pin)&&eq(p.adoption,d.native23_adoption.pin)&&eq(p.current1080,d.current1080.pin),"Provider authority joins");
 must(p.providers.length===163&&eq(p.providers.slice(0,162),old.providers)&&eq(p.providers.slice(162),a.source_and_type_admissions),"First162 literal plus exact one admission");
 must(eq(p.counts,{prior_qualified:162,new_source_and_type_admissions:1,providers:163,total_object_bytes:84608296,new_object_bytes:300096,new_public_types:4,new_ordered_audits:3})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===84608296,"Exact admitted byte/type scope");
 must(a.schema==="P196_FINITE196_NATIVE23_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE23_PARTITION"&&eq(a.findings,[])&&a.complete_batch===true&&a.comparisons===412,"Complete Native23 actual partition");
 must(eq(a.origin,{run_id:53201465042,job_id:164749343999,head:"9b7d6cd0b0d0581cd9c439fc3d3748e0933a0eb0",stage:"57302411008667f40d1b8492b73b16ca912a49de",attempt:1,run_number:1}),"Original Native23 successful activation origin");
 must(a.original_provider_count===162&&a.provider_count_after_admission===163&&a.new_original_object_bytes===300096&&a.provider_recompilations===0&&a.prior_provider_scopes_unchanged===true,"Original source/type scope");
 must(eq(a.prior_actual162,d.actual162.pin)&&eq(a.prior_adoption,d.native22_adoption.pin)&&eq(a.prior_held_base_safety_adoption,m.baseline.held_base_safety_adoption)&&eq(a.prior_native12_adoption,m.baseline.native12_adoption),"Separate prior authorities");
 must(eq([a.source_and_type_admissions.length,a.consumed.length,a.rejected_sources.length,a.uninvoked.length],[1,2,1,1])&&eq(a.unresolved_sources,[])&&eq(a.no_source_entry,[]),"One admitted two consumed one rejected one uninvoked");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE"]),"Exact previous dispositions");
 for(let i=0;i<3;i++){const x=a.source_dispositions[i],t=m.build_order[i];must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&x.consumed===(i!==1),"Exact original source disposition "+i);}
 must(eq(a.consumed,a.source_dispositions.filter(x=>x.consumed))&&eq(a.consumed.map(x=>x.index),[0,2]),"Only actual entered source identities");
 must(a.rejected_sources[0].source.git_blob==="2151affd8d3aab0393bd4a2a0f0189010e9ea305"&&a.rejected_sources[0].consumed===true&&a.rejected_sources[0].admitted===false,"Rejected old TwoCell source consumed without provider credit");
 must(a.uninvoked[0].source.git_blob==="7306761cdae65e079bc0203e9b3bd061a3b507ac"&&a.uninvoked[0].status==="EXPLICIT_UNINVOKED"&&a.uninvoked[0].consumed===false,"Primitive source remains unentered");
 const x=a.source_and_type_admissions[0],t=m.build_order[2];
 must(x.index===2&&x.module===t.module&&eq(x.source,t.source)&&eq(x.driver,t.public_type_audit.source)&&eq(x.source_API,t.api)&&eq(x.source_peer,t.peer)&&eq(x.imports,t.imports)&&x.public_types===4&&eq(x.ordered_source_audits,t.audits)&&eq(x.ordered_type_audits,t.public_type_audit.audits)&&eq(x.original_run,a.origin),"Exact Row25 source complete public types and ordered audits");
 must(eq(x.object,{git_blob:"35aa3f1cfbfaa5fba4a50b9e20ad55051543680f",bytes:300096,sha256:"4dc9c72b2844a2ec643b8e6059e6c65a2ee0420f5a69ce5ba86be03adc9a6fad"})&&x.ordered_source_audits.length===3,"Exact original Row25 object and audit count");
 const ids=[...new Set([...d.current1078.data.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1080_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1080"&&c.count===1080&&new Set(ids).size===1080&&eq(c.excluded_source_ids,ids)&&eq(c.prior_context,d.current1078.pin)&&c.prior_count===1078&&c.entered_native23_count===2&&eq(c.entered_native23,a.consumed)&&eq(c.native23_adoption,d.native23_adoption.pin)&&eq(c.native23_observation,a.observer_result)&&eq(c.native23_inventory,a.inventory)&&eq(c.native23_uninvoked,a.uninvoked)&&eq(c.native23_unresolved,[])&&eq(c.native23_no_source_entry,[]),"Current1080 exact actually consumed union");
 must(!ids.includes("7306761cdae65e079bc0203e9b3bd061a3b507ac"),"Uninvoked Primitive remains fresh");
 must(r.schema==="P196_FINITE196_NATIVE23_ROOT_RATIFICATION_V1"&&r.status==="ROOT_ADOPTED_ACTUAL_SOURCE_AND_COMPLETE_TYPE_RESULTS"&&eq([r.adoption,r.providers,r.current],[d.native23_adoption.pin,d.actual163.pin,d.current1080.pin]),"Exact actual Root ratification schema");
 must(eq(r.prior,{providers:d.actual162.pin,current:d.current1078.pin,adoption:d.native22_adoption.pin,ratification:d.native22_ratification.pin}),"Exact retained prior authority");
 must(eq(r.counts,{providers:163,consumed_ledger:1080,new_admitted_sources:1,new_consumed_sources:2,rejected_sources:1,uninvoked_sources:1,unresolved_sources:0,new_public_types:4,new_ordered_audits:3,new_object_bytes:300096,total_object_bytes:84608296})&&eq(r.uninvoked_sources,a.uninvoked)&&eq(r.rejected_sources,a.rejected_sources),"Exact ratified mixed admission scope");
 must(eq(r.admitted,a.source_and_type_admissions.map(x=>({module:x.module,source:x.source,object:x.object,public_types:x.public_types,printed_axioms:x.printed_axioms}))),"Exact ratified admitted type/axiom projection");
 for(const [u,v]of [["origin","origin"],["observation","observer_result"],["observer_peer","observer_peer"],["member_readback","binary_full_readback"]])must(eq(r[u],a[v]),"Exact original evidence "+u);
 must(eq(a.observer,d.prior_observer.pin)&&eq(a.observer_plan,d.prior_observer_plan.pin)&&eq(a.observer_result,d.prior_observation.pin)&&eq(a.custody,d.prior_custody.pin),"Exact adopted original observer and custody");
 must(r.original_evidence_checkpoint===a.physical_checkpoint.commit&&eq(r.original_evidence_checkpoint_readback,d.prior_physical_readback.pin)&&eq(d.prior_member_readback.pin,a.binary_full_readback)&&eq(d.prior_member_readback.data.physical_stage_readback,d.prior_physical_readback.pin)&&eq(p.binary_full_readback,{prior162:old.binary_full_readback,native23:a.binary_full_readback}),"Complete retained and current byte custody");
 must(eq(r.execution,{original_log_requests:1,actual_observer_invocations:1,complete_observer_results:1,actual_adopter_invocations:1,complete_adopter_results:1,actual_native_activations:1,publisher_invocations:2,prior_provider_or_type_replays:0,old_original_endpoint_requests:0}),"One actual native activation and two publication calls");
 must(eq(a.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1})&&a.actual_observer_invocations===1&&a.complete_results===1&&a.original_job_log_requests===1,"One awaited current complete observer");
 must(d.prior_activation_receipt.data.publisher_invocations===2&&d.prior_activation_receipt.data.actual_native_activations===1&&eq(d.prior_activation_receipt.data.publication_recovery,d.prior_publication_recovery.pin)&&d.prior_publication_recovery.data.candidate_workflow_runs===0&&d.prior_publication_recovery.data.activation_present===false,"Exact first lost-CAS no-entry publication history");
 for(const n of [22,21,20,19,18,17,16])must(eq(a["prior_native"+n+"_observer_execution"],d["native"+n+"_adoption"].data.observer_execution)&&eq(a["prior_native"+n+"_ratification"],m.baseline["native"+n+"_ratification"]),"Exact prior execution "+n);
 must(eq(a.prior_native16_observer_error_history,m.baseline.native16_observer_error_history),"Native16 host-error preserved");
 const rb=d.authority_checkpoint_readback.data;
 must(/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&rb.commit===d.authority_checkpoint&&rb.status==="ALL_PATHS_MATCH"&&rb.mismatches===0&&Number.isSafeInteger(rb.paths)&&rb.paths>0&&rb.checks.length===rb.paths&&rb.checks.every(x=>x.matched),"Complete current authority publication");
 for(const w of [d.actual163,d.current1080,d.native23_adoption,d.native23_ratification])must(rb.checks.some(x=>x.sha===w.pin.git_blob&&x.matched),"Physical authority identity");
 return{adoption:a,ratification:r,providers:p,current:c,ids};
}

function buildNative24CurrentParentQualification(d,H){
 const equal=H.equal,at=(o,p)=>p.reduce((v,k)=>v[k],o),must=(v,m)=>{if(!v)throw Error(m)};
 const prior=d.actual163.data.providers,byPrior=new Map(prior.map((r,i)=>[r.module,{r,i}])),selected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),all=new Set(),roots=[];
 must(prior.length===163&&d.current1080.data.count===1080,"Exact current authority");
 const successor=d.parent_successor,q=successor.data,primitive=selected.get("P196.OriginalMotifPrimitiveTwoObstruction"),growth=selected.get("P196.OriginalMotifTwoCellGrowth"),overrides=[];
 must(equal(H.textPin(successor.raw),successor.pin),"Whole exact additive parent-successor bytes");
 must(q.status==="CURRENT_SOURCE_TYPE_PEER_CLOSED_SUBJECT_EXPLICIT_UNINVOKED"&&equal(q.findings,[])&&equal(q.subject.source,primitive.source.pin)&&equal(q.subject.driver,primitive.driver.pin)&&equal(q.subject.API,primitive.API.pin),"Exact unchanged Primitive subject and parent qualification");
 must(equal(q.retained_whole_subject_peer,primitive.peer.pin)&&equal(q.retained_closure_snapshot,d.closures[primitive.key].pin),"Historical complete peer and closure retained");
 for(const [k,pin]of [["source",growth.source.pin],["driver",growth.driver.pin],["API",growth.API.pin],["peer",growth.peer.pin]])must(equal(q.local_parent[k],pin),"Exact selected parent "+k);
 must(equal(H.textPin(q.local_parent.whole_source_utf8),growth.source.pin),"Whole repaired parent source");
 must(q.used_imported_contract_successors.length===1,"One exact imported endpoint successor");
 for(const x of q.used_imported_contract_successors){const a=x.old_contract,b=x.current_contract;must(a.source.git_blob==="2151affd8d3aab0393bd4a2a0f0189010e9ea305"&&equal(b.source,growth.source.pin)&&a.full_header===b.full_header&&a.full_declaration===b.full_declaration&&equal(H.textPin(b.full_header),b.header_identity)&&equal(H.textPin(b.full_declaration),b.declaration_identity)&&growth.source.raw.slice(b.source_start_utf16,b.source_end_utf16)===b.full_declaration,"Literal complete used endpoint under exact new owner");must(equal(x.current_owner_API,growth.API.pin)&&equal(x.current_owner_peer,growth.peer.pin),"Closed current endpoint owner");}
 must(equal(q.current_authority.providers,d.actual162.pin)&&q.retained_qualified_scopes.length===40,"Forty unchanged exact historical162 ancestor scopes");
 for(const x of q.retained_qualified_scopes){const p=byPrior.get(x.module);must(p&&equal(x.complete_original_scope,p.r)&&equal(x.source,p.r.source)&&equal(x.object,p.r.object),"Whole retained scope "+x.module);}
 function currentNode(n,t,c){
  if(t!==primitive||n.module!==growth.API.data.subject.module)return n;
  must(equal(c.pin,q.retained_closure_snapshot)&&n.source.git_blob==="2151affd8d3aab0393bd4a2a0f0189010e9ea305","Only exact historical TwoCell parent node");
  overrides.push({consumer:t.API.data.subject.module,module:n.module,historical_source:n.source,current_source:growth.source.pin,current_API:growth.API.pin,current_peer:growth.peer.pin,qualification:successor.pin});
  return{...n,source:growth.source.pin};
 }

 for(const t of d.targets){
  must(["SUBJECT","TOP_LEVEL"].includes(t.peer_identity_layout),"Explicit peer identity layout");
  const ps=t.peer_identity_layout==="TOP_LEVEL"?t.peer.data:t.peer.data.subject;
  must(t.peer&&["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(t.peer.data.status)&&equal(ps.source,t.source.pin)&&equal(ps.driver,t.driver.pin)&&equal(ps.API,t.API.pin)&&equal(at(t.peer.data,t.peer_findings_check.path),t.peer_findings_check.expected),"Final closed whole source/type peer");
  const c=d.closures[t.key],cone=at(c.data,t.closure_nodes_path).map(n=>currentNode(n,t,c));
  for(const n of cone){
   const own=selected.get(n.module),p=byPrior.get(n.module);must(own||p,"Closed exact current dependency "+n.module);
   const source=own?own.source.pin:p.r.source,imports=own?[...own.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)):p.r.imports;
   must(equal(n.source,source)&&equal(n.imports,imports),"Current exact source/import owner "+n.module);
   if(!own&&n.object)must(equal(n.object,p.r.object),"Exact retained qualified object "+n.module);all.add(n.module);
  }
  roots.push({module:t.API.data.subject.module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,historical_API_closure:c.pin,full_current_source_cone:cone.map(n=>n.module)});
 }
 must(overrides.length===1,"Exactly one explicit historical parent source is rebound");
 const nodes=[...all].sort().map(module=>{
  const t=selected.get(module);
  if(t)return{module,source:t.source.pin,driver:t.driver.pin,API:t.API.pin,peer:t.peer.pin,imports:[...t.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)),status:"SELECTED_FRESH_SOURCE_DISTINCT_PEER_CLOSED_NATIVE_PENDING",object:null};
  const {r,i}=byPrior.get(module);
  return{module,source:r.source,object:r.object,imports:r.imports,status:"EXACT_CURRENT163_QUALIFIED_PROVIDER",qualification:{document:d.actual163.pin,path:["providers",i]},original_scope_fields:Object.fromEntries(["status","kind","qualification"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>[k,r[k]])),scope:"Complete original provider row remains authoritative at its exact locator; no source/type scope is enlarged."};
 });
 return{schema:"P196_NATIVE24_CURRENT_QUALIFIED_SOURCE_OWNER_JOIN_V1",status:"COMPLETE_EXACT_CURRENT163_PLUS_SELECTED_FRESH_SOURCE_CLOSURE",authority:{providers:d.actual163.pin,current:d.current1080.pin,adoption:d.native23_adoption.pin,ratification:d.native23_ratification.pin,publication_checkpoint:d.authority_checkpoint},roots,nodes,parent_successor:successor.pin,historical_owner_overrides:overrides,counts:{project_modules:nodes.length,qualified:nodes.filter(n=>n.object!==null).length,selected_fresh:nodes.filter(n=>n.object===null).length},qualification:"Original API snapshots and closure texts remain unchanged. Exact current owners are joined to actual163; selected sources remain native pending. Held BaseSafety's distinct source/type origins are preserved by its whole row.",native_invocations:0,provider_recompilations:0,source_edits:0};
}

function checkNative24Packet(d,H){
const checks=[],same=(a,b)=>H.equal(a,b),at=(o,p)=>p.reduce((x,k)=>x[k],o),ck=(name,pass)=>checks.push({name,pass:!!pass});
const ad=d.native23_adoption.data,rat=d.native23_ratification.data,pPrior=d.actual162.data,pCurrent=d.actual163.data,cur=d.current1080.data;
recordNative23Authority(d,H,ck);
for(const[name,w]of Object.entries(d.authority_documents))ck(name+" full document bytes",same(H.textPin(w.raw),w.pin));
ck("Held BaseSafety separate original source and type origins preserved",same(pCurrent.providers[129],pPrior.providers[129])&&pCurrent.providers[129].original_run.run_id===53143451248&&pCurrent.providers[129].imported_type_original_run.run_id===53157969285&&pCurrent.providers[129].source_consumption_delta===0);
const available=new Set(pCurrent.providers.map(p=>p.module)),byProvider=new Map(pCurrent.providers.map(p=>[p.module,p])),bySelected=new Map(d.targets.map(t=>[t.API.data.subject.module,t])),sdk=d.prior_manifest.data.official_sdk_modules;
ck("All163 original imports remain closed",pCurrent.providers.every(p=>p.imports.every(i=>available.has(i)||sdk.includes(i))));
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
 for(const historical of at(d.closures[x.key].data,x.closure_nodes_path)){
  let node=historical;
  if(module==="P196.OriginalMotifPrimitiveTwoObstruction"&&node.module==="P196.OriginalMotifTwoCellGrowth"){
   ck("Only exact historical Primitive parent owner resolves additively",node.source.git_blob==="2151affd8d3aab0393bd4a2a0f0189010e9ea305"&&same(d.parent_successor.data.local_parent.source,bySelected.get(node.module).source.pin));
   node={...historical,source:d.parent_successor.data.local_parent.source};
  }
  const sel=bySelected.get(node.module),prior=byProvider.get(node.module);
  ck(module+" current closure "+node.module,sel?same(node.source,sel.source.pin)&&same(node.imports,[...sel.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/))):!!prior&&same(node.source,prior.source)&&same(node.imports,prior.imports));
 }
 available.add(module);
}
const m=d.manifest.data,expected={copied_providers:163,copied_object_bytes:84608296,new_sources:d.targets.length,source_bytes:d.targets.reduce((n,t)=>n+t.source.pin.bytes,0),drivers:d.targets.length,driver_bytes:d.targets.reduce((n,t)=>n+t.driver.pin.bytes,0),public_types:d.targets.reduce((n,t)=>n+t.API.data.public_types.length,0),ordered_audits:d.targets.reduce((n,t)=>n+at(t.API.data,t.api_ordered_audits_path).length,0)};
ck("Frozen counts derive only from closed selected packets",same(m.counts,expected));
ck("Exact manifest current163 and1080",same(m.baseline.actual163,d.actual163.pin)&&same(m.baseline.native23_adoption,d.native23_adoption.pin)&&same(m.baseline.native23_ratification,d.native23_ratification.pin)&&same(m.current_consumption,{authority:d.current1080.pin,count:1080,excluded_source_ids:cur.excluded_source_ids}));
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
ck("Exact current1080 constant",ctl.includes("CURRENT_CONSUMED_COUNT=1080"));
const oldLoop=oldFns.validate_inputs.slice(oldFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
const currentLoop=newFns.validate_inputs.slice(newFns.validate_inputs.indexOf('    available = {p["module"] for p in providers}'));
ck("Entire source and full-type intake loop byte-literal",oldLoop===currentLoop);
ck("All frozen source peer adapters exact",m.build_order.every((t,i)=>t.peer_identity_layout===d.targets[i].peer_identity_layout));
ck("Flat Root release activation guard preserved",newFns.activation_guard.includes('release["controller"] == a["controller"] and release["manifest"] == MANIFEST_PIN')&&newFns.activation_guard.includes('release["workflow"] == a["workflow"] and release["peer"] == a["peer"]'));
const wf=d.primary.workflow.raw;
ck("Bootstrap exact controller pin",wf.includes("pin="+JSON.stringify(d.primary.controller.pin)));
ck("Bootstrap first run and attempt",wf.includes('github.run_attempt == 1 && github.run_number == 1'));
ck("Current163 copy label",wf.includes("Copy163 exact existing objects"));
ck("Current workflow temp writer and reader",wf.includes('p196-finite196-native24-controller.py").write_bytes(raw)')&&wf.includes('python3 "$RUNNER_TEMP/p196-finite196-native24-controller.py"'));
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

ck("Complete fixed four-source selection",d.targets.length===4&&same(m.build_order.map(t=>t.source.git_blob),["2a6e81d68cf0830792e3fa01eceb6ca6070f31b2","7306761cdae65e079bc0203e9b3bd061a3b507ac","13ab85e2c86bdb66b610ec7eefcd2ca73f5b729b","f84c7f76c4ba5540df6233a7065c850de3df869e"]));
ck("Complete nine types and nine audits",m.counts.public_types===9&&m.counts.ordered_audits===9&&m.counts.source_bytes===43484&&m.counts.driver_bytes===4480);
const union=[...new Set(d.targets.flatMap(t=>at(d.closures[t.key].data,t.closure_nodes_path).map(n=>n.module)))].sort(),own=d.current_parent_qualification.data;
ck("Exact whole current owner join",same(m.current_parent_qualification,d.current_parent_qualification.pin)&&same(own.nodes.map(n=>n.module),union)&&same(own.counts,{project_modules:union.length,qualified:union.filter(n=>byProvider.has(n)).length,selected_fresh:4})&&own.nodes.every(n=>n.object===null?bySelected.has(n.module):byProvider.has(n.module)));
ck("Whole current owner document exact",same(H.textPin(d.current_parent_qualification.raw),d.current_parent_qualification.pin));
ck("Complete parent qualification reconstructs from immutable scopes",same(buildNative24CurrentParentQualification(d,H),d.current_parent_qualification.data));
ck("One exact pending-parent successor leaves old subject API literal",own.historical_owner_overrides.length===1&&same(own.parent_successor,d.parent_successor.pin)&&same(d.targets[1].API.pin,d.parent_successor.data.retained_API_snapshot));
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
const ownAuthority=ctl.slice(ctl.indexOf('    adoption23 = '),ctl.indexOf('    available = {p["module"] for p in providers}'));
ck("Complete added authority block exact",ownAuthority===d.authority_block+"\n");
for(const[name,obj]of [["adoption23",ad],["current23",cur],["providers24",pCurrent],["ratification23",rat]]){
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
const findings=checks.filter(c=>!c.pass);
return{schema:"P196_NATIVE24_COMPLETE_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS",comparisons:checks.length,findings,checks,native_invocations:0,source_or_type_compiler_invocations:0,actual_observer_invocations:0,publisher_invocations:0,ref_actions:0};
}
function reviewNative24Root(d,I,H){
 const r=checkNative24Packet(d,H),base=r.comparisons,ck=(name,pass)=>r.checks.push({name:"ROOT "+name,pass:!!pass}),eq=(n,a,b)=>ck(n,H.equal(a,b));
 for(const[n,w]of Object.entries(d.primary)){eq(n+" interface tuple",I.subject[n],w.pin);eq(n+" whole inverse output",[d.text_inverses[n].after_utf8,d.text_inverses[n].after],[w.raw,w.pin]);}
 eq("whole prior controller",[d.text_inverses.controller.before_utf8,d.text_inverses.controller.before],[d.controller_before.raw,d.controller_before.pin]);
 eq("whole prior manifest",[d.text_inverses.manifest.before_utf8,d.text_inverses.manifest.before],[d.prior_manifest.raw,d.prior_manifest.pin]);
 const E=d.text_inverses.controller.ordered_edits;
 eq("exact23 regions",E.length,23);eq("six lowercase identities",E.slice(0,6).map(e=>[e.before,e.after]),Array.from({length:6},()=>["native23","native24"]));
 eq("eight uppercase identities",E.slice(6,14).map(e=>[e.before,e.after]),Array.from({length:8},()=>["NATIVE23","NATIVE24"]));
 eq("copy label",E[14].after,E[14].before.replace("162","163"));eq("manifest constant",E[15].after,"MANIFEST_PIN="+JSON.stringify(d.primary.manifest.pin));
 const counts={copied_providers:163,copied_object_bytes:84608296,new_sources:4,source_bytes:43484,drivers:4,driver_bytes:4480,public_types:9,ordered_audits:9};
 eq("count constant",E[16].after,"EXPECTED_COUNTS="+JSON.stringify(counts));eq("consumed count",E[17].after,"CURRENT_CONSUMED_COUNT=1080");
 eq("historical consumed frozen",E[18].after,E[18].before.replaceAll("CURRENT_CONSUMED_COUNT","1078"));eq("historical provider frozen",E[19].after,E[19].before.replace('EXPECTED_COUNTS["copied_providers"]',"162"));eq("historical object bytes",E[20].after,'sum(r["object"]["bytes"] for r in providers23["providers"]) == 84308200');
 eq("exact new authority block",E[21].after,d.authority_block+"\n");
 eq("exact old authority extent",E[21].before,'    require(current22["excluded_source_ids"] == m["current_consumption"]["excluded_source_ids"] and\n        m["current_consumption"]["authority"] == m["baseline"]["current1078"] and\n        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,\n        "Complete current1078 exclusion set")\n    providers = providers23["providers"]\n');
 eq("object label", [E[22].before,E[22].after],["COPIED_ACTUAL162_EXISTING_SCOPE_NO_REEXECUTION","COPIED_ACTUAL163_EXISTING_SCOPE_NO_REEXECUTION"]);
 const funcs=s=>{const ms=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));},old=funcs(d.controller_before.raw),now=funcs(d.primary.controller.raw);
 for(const n of ["require","sha","blobsha","check","save","strings","transport_event","request","download","imports_of","install_runtime","audits","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object","identity","encode_json","select_path","emit_cloud_files","publish_blob"])eq("literal inherited function "+n,now[n],old[n]);
 const loop=s=>s.slice(s.indexOf('    available = {p["module"] for p in providers}'),s.indexOf("\ndef restore_qualified"));eq("literal complete source/type intake",loop(d.primary.controller.raw),loop(d.controller_before.raw));
 const m=d.manifest.data,p=d.prior_manifest.data;for(const[k,v]of Object.entries(p.baseline))eq("retained baseline "+k,m.baseline[k],v);
 for(const k of ["runtime","sdk_provenance","limits","preservation"])eq("unchanged "+k,m[k],p[k]);eq("manifest counts",m.counts,counts);
 eq("CP716 authority checkpoint",d.authority_checkpoint,"ef383e0e9cd73178d8bd4082d7ed48b9e83ea394");eq("CP716 readback",m.baseline.native23_adoption_checkpoint_readback,d.authority_checkpoint_readback.pin);
 eq("complete exclusion set",m.current_consumption,{authority:d.current1080.pin,count:1080,excluded_source_ids:d.current1080.data.excluded_source_ids});
 eq("four frozen source identities",m.build_order.map(x=>x.source.git_blob),["2a6e81d68cf0830792e3fa01eceb6ca6070f31b2","7306761cdae65e079bc0203e9b3bd061a3b507ac","13ab85e2c86bdb66b610ec7eefcd2ca73f5b729b","f84c7f76c4ba5540df6233a7065c850de3df869e"]);
 eq("full public types",m.build_order.map(x=>x.public_type_audit.public_type_count),[2,2,3,2]);eq("complete ordered audits",m.build_order.map(x=>x.audits.length),[2,2,3,2]);
 for(let i=0;i<d.targets.length;i++){const t=d.targets[i],row=m.build_order[i];eq(t.key+" exact tuple",[row.source,row.public_type_audit.source,row.api,row.peer],[t.source.pin,t.driver.pin,t.API.pin,t.peer.pin]);eq(t.key+" full API paths",[row.api_source_text_path,row.api_driver_text_path,row.api_ordered_audits_path],[t.api_source_text_path,t.api_driver_text_path,t.api_ordered_audits_path]);eq(t.key+" closed peer",[row.peer_status,row.peer_identity_layout,row.peer_findings_check],[t.peer.data.status,"SUBJECT",{path:["findings"],expected:[]}]);eq(t.key+" all public types",row.public_type_audit.public_type_count,t.API.data.public_types.length);}
 const O=d.current_parent_qualification.data.historical_owner_overrides;eq("one exact historical owner override",O.length,1);
 eq("same Primitive consumer",O[0].consumer,"P196.OriginalMotifPrimitiveTwoObstruction");eq("same TwoCell owner",O[0].module,"P196.OriginalMotifTwoCellGrowth");
 eq("only measured rejected parent replaced",O[0].historical_source.git_blob,"2151affd8d3aab0393bd4a2a0f0189010e9ea305");
 eq("exact repaired parent",O[0].current_source,d.targets[0].source.pin);eq("exact repaired API",O[0].current_API,d.targets[0].API.pin);eq("exact repaired peer",O[0].current_peer,d.targets[0].peer.pin);eq("successor qualification",O[0].qualification,d.parent_successor.pin);
 eq("Primitive own tuple unchanged",d.targets[1].source.pin.git_blob,"7306761cdae65e079bc0203e9b3bd061a3b507ac");ck("Primitive still fresh",!d.current1080.data.excluded_source_ids.includes(d.targets[1].source.pin.git_blob));
 eq("prior mixed partition",[d.native23_adoption.data.source_and_type_admissions.length,d.native23_adoption.data.consumed.length,d.native23_adoption.data.rejected_sources.length,d.native23_adoption.data.uninvoked.length],[1,2,1,1]);
 eq("publisher/native distinct",[d.native23_ratification.data.execution.publisher_invocations,d.native23_ratification.data.execution.actual_native_activations],[2,1]);
 const pub=d.primary.publisher.raw;eq("publisher identity-only successor",pub,d.text_inverses.publisher.before_utf8.replaceAll("native23","native24").replaceAll("Native23","Native24").replaceAll("NATIVE23","NATIVE24"));
 ck("publisher parent CAS",pub.includes("expected_sha:head")&&pub.includes("force:false")&&pub.includes('status!=="ALL_PATHS_MATCH"'));
 ck("activation-only mutation",pub.includes('const entries=[{path:root+"/ACTIVATE.json",mode:"100644",type:"blob",sha:ap.git_blob}]'));
 eq("peer consumer",I.root_peer_required,{status:"CLOSED_COMPACT_FINITE196_NATIVE24_CONTROL",subject:Object.fromEntries(Object.entries(d.primary).map(([k,w])=>[k,w.pin])),findings:[]});
 eq("activation exact counts",[I.activation_contract.source_count,I.activation_contract.full_public_type_count,I.activation_contract.ordered_audit_count],[4,9,9]);
 ck("no original retry",I.activation_contract.automatic_retry_allowed===false&&d.primary.workflow.raw.includes("github.run_attempt == 1 && github.run_number == 1"));
 r.schema="P196_NATIVE24_ROOT_CONTROL_CHECKS_V1";r.comparisons=r.checks.length;r.findings=r.checks.filter(x=>!x.pass);r.status=r.findings.length?"FINDINGS":"ALL_EXACT_STATIC_CHECKS_PASS";r.independent_root_checks=r.comparisons-base;return r;
}
