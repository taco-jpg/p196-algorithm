function validateNative20Authority(d,H){
 const eq=H.equal,must=(x,s)=>{if(!x)throw Error(s);},m=d.prior_manifest.data,a=d.native20_adoption.data,r=d.native20_ratification.data,p=d.actual156.data,old=d.actual155.data,c=d.current1071.data;
 for(const w of [d.actual156,d.current1071,d.native20_adoption,d.native20_ratification,d.actual155,d.current1069,d.authority_checkpoint_readback])must(eq(H.textPin(w.raw),w.pin),"Whole authority bytes");
 must(p.schema==="P196_ACTUAL156_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE20_PARTITION_ADOPTED","Actual156 schema/status");
 must(eq(p.retained_actual155,d.actual155.pin)&&eq(p.adoption,d.native20_adoption.pin)&&eq(p.current1071,d.current1071.pin),"Provider authority joins");
 must(p.providers.length===156&&eq(p.providers.slice(0,155),old.providers)&&eq(p.providers.slice(155),a.source_and_type_admissions),"First155 literal plus exact Scalar admission");
 must(eq(p.counts,{prior_qualified:155,new_source_and_type_admissions:1,providers:156,total_object_bytes:82999824,new_object_bytes:195392,new_public_types:5,new_ordered_audits:5})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===82999824,"Exact admitted byte/type scope");
 must(a.schema==="P196_FINITE196_NATIVE20_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE20_PARTITION"&&eq(a.findings,[])&&a.complete_batch===true&&a.comparisons===412,"Complete Native20 actual partition");
 must(eq(a.origin,{run_id:53190452335,job_id:164714369602,head:"a8de9f3c9829918572859bc60eb4d1c77570f997",stage:"0840615f4345efaca1947cb35e05c072f16368b1",attempt:1,run_number:1}),"Original Native20 origin");
 must(a.original_provider_count===155&&a.provider_count_after_admission===156&&a.new_original_object_bytes===195392&&a.provider_recompilations===0&&a.prior_provider_scopes_unchanged===true,"Original source/type scope");
 must(eq(a.prior_actual155,d.actual155.pin)&&eq(a.prior_adoption,d.native19_adoption.pin)&&eq(a.prior_held_base_safety_adoption,m.baseline.held_base_safety_adoption)&&eq(a.prior_native12_adoption,m.baseline.native12_adoption),"Separate prior authorities");
 must(a.source_and_type_admissions.length===1&&a.consumed.length===2&&a.rejected_sources.length===1&&a.uninvoked.length===1&&eq(a.unresolved_sources,[])&&eq(a.no_source_entry,[]),"One admitted two consumed one rejected one uninvoked");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED","EXPLICIT_UNINVOKED"]),"Exact previous dispositions");
 for(let i=0;i<3;i++){const x=a.source_dispositions[i],t=m.build_order[i];must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&x.consumed===(i<2),"Exact original source disposition "+i);}
 must(eq(a.consumed,a.source_dispositions.slice(0,2)),"Only actual entered source identities");
 const admitted=a.source_and_type_admissions[0],t=m.build_order[0];
 must(admitted.index===0&&admitted.module===t.module&&eq(admitted.source,t.source)&&eq(admitted.driver,t.public_type_audit.source)&&eq(admitted.source_API,t.api)&&eq(admitted.source_peer,t.peer)&&eq(admitted.imports,t.imports)&&admitted.public_types===5&&eq(admitted.ordered_source_audits,t.audits)&&eq(admitted.ordered_type_audits,t.public_type_audit.audits)&&admitted.ordered_source_audits.length===5&&eq(admitted.original_run,a.origin),"Exact admitted complete Scalar source/type/API");
 must(admitted.source.git_blob==="6ce5a9e58079675f8c4295de0aa7123c8ea02588"&&admitted.object.git_blob==="033a0948d89fcf4d2217300d9ce502d819cf4b7a"&&admitted.object.bytes===195392,"Exact original Scalar object");
 const rejected=a.rejected_sources[0],untouched=a.uninvoked[0];
 must(rejected.index===1&&eq(rejected.source,m.build_order[1].source)&&rejected.status==="SOURCE_REJECTED"&&rejected.consumed===true&&rejected.admitted===false&&rejected.source.git_blob==="9347e0f8d02bc25a8ff8202982e0d2cdb2398b8c","Old AllFrames consumed and unqualified");
 must(eq(untouched,a.source_dispositions[2])&&untouched.index===2&&untouched.status==="EXPLICIT_UNINVOKED"&&untouched.consumed===false&&untouched.source.git_blob==="c2d52d804dfb04275751cd47db49d3fdba660985","Unchanged consumer explicitly uninvoked");
 const ids=[...new Set([...d.current1069.data.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1071_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1071"&&c.count===1071&&new Set(ids).size===1071&&eq(c.excluded_source_ids,ids)&&eq(c.prior_context,d.current1069.pin)&&c.prior_count===1069&&c.entered_native20_count===2&&eq(c.entered_native20,a.consumed)&&eq(c.native20_adoption,d.native20_adoption.pin)&&eq(c.native20_observation,a.observer_result)&&eq(c.native20_inventory,a.inventory)&&eq(c.native20_uninvoked,a.uninvoked)&&eq(c.native20_unresolved,[])&&eq(c.native20_no_source_entry,[])&&!ids.includes(untouched.source.git_blob),"Current1071 exact consumed union retains unentered consumer");
 must(r.schema==="P196_FINITE196_NATIVE20_ROOT_RATIFICATION_V1"&&r.status==="ADOPTED_ACTUAL_SOURCE_AND_FULL_TYPE_RESULTS"&&eq([r.adoption,r.providers,r.current],[d.native20_adoption.pin,d.actual156.pin,d.current1071.pin])&&eq(r.prior_providers,d.actual155.pin)&&r.first155_rows_literal===true,"Exact Root ratification");
 must(eq(r.counts,{prior_providers:155,admitted:1,providers:156,entered:2,rejected:1,uninvoked:1,unresolved:0,no_source_entry:0,exclusions:1071,new_public_types:5,new_ordered_audits:5})&&r.total_object_bytes===82999824&&eq(r.uninvoked_sources,a.uninvoked),"Exact ratified admitted rejected and uninvoked scope");
 for(const [x,y]of [["origin","origin"],["observer","observer"],["observation","observer_result"],["observer_peer","observer_peer"],["member_readback","binary_full_readback"],["custody","custody"]])must(eq(r[x],a[y]),"Exact original evidence "+x);
 must(r.physical_evidence_checkpoint===a.physical_checkpoint.commit&&eq(p.binary_full_readback,{prior155:old.binary_full_readback,native20:a.binary_full_readback}),"Complete retained and current byte custody");
 must(eq(r.execution,{current_observer_invocations:1,current_complete_observer_results:1,current_adopter_invocations:1,current_original_job_log_requests:1,prior_native19_observer_invocations:1,prior_native19_complete_observer_results:1,prior_native18_observer_invocations:1,prior_native18_complete_observer_results:1,prior_native17_observer_invocations:1,prior_native17_complete_observer_results:1,prior_native16_observer_invocations:2,prior_native16_complete_observer_results:1,native_replays:0,provider_reexecution:0}),"Distinct exact execution accounting");
 must(eq(a.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1})&&a.actual_observer_invocations===1&&a.complete_results===1&&a.original_job_log_requests===1,"One awaited current complete observer");
 for(const n of [19,18,17,16])must(eq(a["prior_native"+n+"_observer_execution"],d["native"+n+"_adoption"].data.observer_execution)&&eq(a["prior_native"+n+"_ratification"],m.baseline["native"+n+"_ratification"]),"Exact prior execution "+n);
 must(eq(a.prior_native16_observer_error_history,m.baseline.native16_observer_error_history),"Native16 host-error preserved");
 const rb=d.authority_checkpoint_readback.data;
 must(/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&rb.commit===d.authority_checkpoint&&rb.status==="ALL_PATHS_MATCH"&&rb.mismatches===0&&Number.isSafeInteger(rb.paths)&&rb.paths>0&&rb.checks.length===rb.paths&&rb.checks.every(x=>x.matched),"Complete current authority publication");
 for(const w of [d.actual156,d.current1071,d.native20_adoption,d.native20_ratification])must(rb.checks.some(x=>x.sha===w.pin.git_blob&&x.matched),"Physical authority identity");
 return{adoption:a,ratification:r,providers:p,current:c,ids};
}

function buildNative21Manifest(d,H){
 const same=(a,b)=>H.equal(a,b),must=(v,m)=>{if(!v)throw Error(m)},at=(v,p)=>p.reduce((x,k)=>x[k],v);
 must(d.targets.length===5,"Exactly the fixed five fresh sources");
 const old=d.prior_manifest.data,providers=d.actual156.data.providers,ids=d.current1071.data.excluded_source_ids;
 must(providers.length===156&&providers.reduce((n,p)=>n+p.object.bytes,0)===82999824,"Exact current156 baseline");
 must(ids.length===1071&&new Set(ids).size===1071,"Exact current1071 exclusion set");
 const available=new Set(providers.map(p=>p.module)),build=[],drivers={};
 for(const [index,x] of d.targets.entries()){
  const a=x.API.data,p=x.peer.data,module=a.subject.module,pc=x.peer_findings_check;
  must(["SUBJECT","TOP_LEVEL"].includes(x.peer_identity_layout),"Explicit exact peer identity layout");
  const ps=x.peer_identity_layout==="TOP_LEVEL"?p:p.subject;
  for(const w of [x.source,x.driver,x.API,x.peer])must(same(H.textPin(w.raw),w.pin),"Complete immutable target");
  must(same(a.subject.source,x.source.pin)&&same(a.subject.driver,x.driver.pin),"Whole API subject identity");
  must(at(a,x.api_source_text_path)===x.source.raw&&at(a,x.api_driver_text_path)===x.driver.raw,"Whole source and driver bytes");
  must(["COMPLETE_SOURCE_AND_IMPORTED_TYPE_PEER_CLOSED_NATIVE_PENDING","CLOSED_SOURCE_TYPE_API_REVIEW_PENDING_NATIVE"].includes(p.status)&&same(at(p,pc.path),pc.expected)&&same(ps.source,x.source.pin)&&same(ps.driver,x.driver.pin)&&same(ps.API,x.API.pin),"Closed exact source/type/API peer");
  must(!ids.includes(x.source.pin.git_blob)&&!available.has(module),"Fresh unconsumed subject");
  const imports=[...x.source.raw.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  must(imports.every(i=>available.has(i)||old.official_sdk_modules.includes(i)),"Topological current import closure");
  const audits=at(a,x.api_ordered_audits_path),namespace=a.subject.namespace||module;
  must(a.public_types.length>0,"Complete public type packet");
  const sourceAudits=[...x.source.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1].includes(".")?m[1]:namespace+"."+m[1]);
  const driverAudits=[...x.driver.raw.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
  must(same(sourceAudits,audits)&&same(driverAudits,audits),"Exact ordered source/driver audits");
  const audit={module,source:x.driver.pin,relative_source:module.replaceAll(".","/")+"ImportedPublicTypes.lean",public_type_count:a.public_types.length,structure_field_count:a.public_types.filter(t=>["STRUCTURE_FIELD","GENERATED_STRUCTURE_PROJECTION"].includes(t.kind)).length,audits};
  const row={index,module,relative_source:module.replaceAll(".","/")+".lean",source:x.source.pin,role:"new_guard_source",imports,audits,namespace,api:x.API.pin,peer:x.peer.pin,public_type_audit:audit,evidence_kind:"WHOLE_SOURCE_FULL_IMPORTED_PUBLIC_TYPES_DISTINCT_PEER_NATIVE_PENDING",api_source_text_path:x.api_source_text_path,api_driver_text_path:x.api_driver_text_path,api_ordered_audits_path:x.api_ordered_audits_path,peer_status:p.status,peer_findings_check:pc,peer_identity_layout:x.peer_identity_layout};
  build.push(row);drivers[module]=audit;available.add(module);
 }
 const verified=validateNative20Authority(d,H),ad=verified.adoption,m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE21_MANIFEST_V1";m.status="FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native21";m.workflow_path=".github/workflows/research-494839-finite196-native21-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.baseline.actual156=d.actual156.pin;m.baseline.native20_adoption=d.native20_adoption.pin;m.baseline.current1071=d.current1071.pin;m.baseline.native20_ratification=d.native20_ratification.pin;
 m.baseline.native20_member_readback=ad.binary_full_readback;m.baseline.native20_raw_evidence_checkpoint=ad.physical_checkpoint.commit;
 m.baseline.native20_adoption_checkpoint=d.authority_checkpoint;m.baseline.native20_adoption_checkpoint_readback=d.authority_checkpoint_readback.pin;
 m.current_consumption={authority:d.current1071.pin,count:1071,excluded_source_ids:ids};m.build_order=build;m.public_type_audits_by_module=drivers;
 m.counts={copied_providers:providers.length,copied_object_bytes:providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:build.length,source_bytes:build.reduce((n,t)=>n+t.source.bytes,0),drivers:build.length,driver_bytes:build.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:build.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:build.reduce((n,t)=>n+t.audits.length,0)};
 must(same(m.counts,{copied_providers:156,copied_object_bytes:82999824,new_sources:5,source_bytes:38761,drivers:5,driver_bytes:5979,public_types:11,ordered_audits:11}),"Exact fixed repaired AllFrames, uninvoked consumer, Trace, ActualEntry and CycleSign cohort");
 m.current_parent_qualification=d.current_parent_qualification.pin;
 m.qualification="Only the fixed five distinct peer-closed fresh source identities and exact complete imported-type drivers may execute. All156 admitted providers are copied with their exact original source/object/type scopes, including separately qualified held BaseSafety and the newly admitted ScalarRepair6ce. First155 provider rows remain literal. Native20 consumed Scalar6ce and rejected AllFrames9347; its blocked c2d consumer was explicitly uninvoked and remains eligible under its unchanged source identity and current metadata. Current Native20 and prior19/18/17 observer1/complete1 histories retain older Native16 observer2/complete1 and its host-error record. Original definitions, source/type/runtime/object/axiom gates remain unchanged. No prior provider, source, driver or original-result replay is authorized.";
 return m;
}
