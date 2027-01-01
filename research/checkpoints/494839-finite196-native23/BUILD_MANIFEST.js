function validateNative22Authority(d,H){
 const eq=H.equal,must=(x,s)=>{if(!x)throw Error(s);},m=d.prior_manifest.data,a=d.native22_adoption.data,r=d.native22_ratification.data,p=d.actual162.data,old=d.actual159.data,c=d.current1078.data;
 for(const w of [d.actual162,d.current1078,d.native22_adoption,d.native22_ratification,d.actual159,d.current1075,d.native21_adoption,d.native21_ratification,d.authority_checkpoint_readback])must(eq(H.textPin(w.raw),w.pin),"Whole authority bytes");
 must(p.schema==="P196_ACTUAL162_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE22_PARTITION_ADOPTED","Actual162 schema/status");
 must(eq(p.retained_actual159,d.actual159.pin)&&eq(p.adoption,d.native22_adoption.pin)&&eq(p.current1078,d.current1078.pin),"Provider authority joins");
 must(p.providers.length===162&&eq(p.providers.slice(0,159),old.providers)&&eq(p.providers.slice(159),a.source_and_type_admissions),"First159 literal plus exact three admissions");
 must(eq(p.counts,{prior_qualified:159,new_source_and_type_admissions:3,providers:162,total_object_bytes:84308200,new_object_bytes:555792,new_public_types:5,new_ordered_audits:5})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===84308200,"Exact admitted byte/type scope");
 must(a.schema==="P196_FINITE196_NATIVE22_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE22_PARTITION"&&eq(a.findings,[])&&a.complete_batch===true&&a.comparisons===662,"Complete Native22 actual partition");
 must(eq(a.origin,{run_id:53197549480,job_id:164736947671,head:"e55680d149ff9587aac1354219d75cb96f8ceb96",stage:"1992c37bd9f5082a9ad0dfa99044333abcd7ad4f",attempt:1,run_number:1}),"Original Native22 origin");
 must(a.original_provider_count===159&&a.provider_count_after_admission===162&&a.new_original_object_bytes===555792&&a.provider_recompilations===0&&a.prior_provider_scopes_unchanged===true,"Original source/type scope");
 must(eq(a.prior_actual159,d.actual159.pin)&&eq(a.prior_adoption,d.native21_adoption.pin)&&eq(a.prior_held_base_safety_adoption,m.baseline.held_base_safety_adoption)&&eq(a.prior_native12_adoption,m.baseline.native12_adoption),"Separate prior authorities");
 must(a.source_and_type_admissions.length===3&&a.consumed.length===3&&eq(a.rejected_sources,[])&&eq(a.uninvoked,[])&&eq(a.unresolved_sources,[])&&eq(a.no_source_entry,[]),"Three admitted and consumed; all other dispositions empty");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"]),"Exact previous dispositions");
 for(let i=0;i<3;i++){const x=a.source_dispositions[i],t=m.build_order[i];must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&x.consumed===true,"Exact original source disposition "+i);}
 must(eq(a.consumed,a.source_dispositions)&&eq(a.consumed.map(x=>x.index),[0,1,2]),"Only actual entered source identities");
 const expectedObjects=[
  ["0ad29c870460e66b4a37bf795df630eee3ef0bee",371160,"e966981d397e6ae2acce4d0e5d96e63a2ea39e922282c86104d755198ab133d7"],
  ["9446dd7aaac0150518f31b3a656a776ddd086fd9",80112,"2ab42e563ce796315c5a9cfea674604babde0b70515115f48ac65c1e34d72f99"],
  ["b1952b093dc66c86415d2b4d144f2231242937dd",104520,"9522838ca5a88a8c627ef2a8434137c42137a5cf305e56ad1ce41758ed5792bd"]
 ];
 for(let i=0;i<3;i++){const x=a.source_and_type_admissions[i],t=m.build_order[i],z=expectedObjects[i];
  must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&eq(x.driver,t.public_type_audit.source)&&eq(x.source_API,t.api)&&eq(x.source_peer,t.peer)&&eq(x.imports,t.imports)&&x.public_types===t.public_type_audit.public_type_count&&eq(x.ordered_source_audits,t.audits)&&eq(x.ordered_type_audits,t.public_type_audit.audits)&&eq(x.original_run,a.origin),"Exact admitted complete source/type/API "+i);
  must(eq(x.object,{git_blob:z[0],bytes:z[1],sha256:z[2]}),"Exact original admitted object "+i);
 }
 must(eq(a.source_and_type_admissions.map(x=>x.public_types),[2,2,1])&&eq(a.source_and_type_admissions.map(x=>x.ordered_source_audits.length),[2,2,1]),"Exact five complete types and audits");
 const ids=[...new Set([...d.current1075.data.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1078_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1078"&&c.count===1078&&new Set(ids).size===1078&&eq(c.excluded_source_ids,ids)&&eq(c.prior_context,d.current1075.pin)&&c.prior_count===1075&&c.entered_native22_count===3&&eq(c.entered_native22,a.consumed)&&eq(c.native22_adoption,d.native22_adoption.pin)&&eq(c.native22_observation,a.observer_result)&&eq(c.native22_inventory,a.inventory)&&eq(c.native22_uninvoked,[])&&eq(c.native22_unresolved,[])&&eq(c.native22_no_source_entry,[]),"Current1078 exact three-source consumed union");
 must(r.schema==="P196_NATIVE22_ROOT_ACTUAL_ADOPTION_RATIFICATION_V1"&&r.status==="ROOT_RATIFIED_ACTUAL162_CURRENT1078"&&eq([r.adoption,r.providers,r.current],[d.native22_adoption.pin,d.actual162.pin,d.current1078.pin]),"Exact Root ratification");
 must(eq(r.prior,{providers:d.actual159.pin,current:d.current1075.pin,adoption:d.native21_adoption.pin,ratification:d.native21_ratification.pin}),"Exact retained prior authority");
 must(eq(r.counts,{providers:162,current_consumed:1078,new_admissions:3,new_consumed:3,new_full_types:5,new_ordered_audits:5,total_object_bytes:84308200,new_object_bytes:555792})&&eq(r.uninvoked_sources,[])&&eq(r.rejected_sources,[]),"Exact ratified complete admission scope");
 must(eq(r.admitted,a.source_and_type_admissions.map(x=>({module:x.module,source:x.source,object:x.object}))),"Exact ratified admission projection");
 for(const [x,y]of [["origin","origin"],["observation","observer_result"],["observer_peer","observer_peer"],["member_readback","binary_full_readback"]])must(eq(r[x],a[y]),"Exact original evidence "+x);
 must(eq(a.observer,d.prior_observer.pin)&&eq(a.observer_plan,d.prior_observer_plan.pin)&&eq(a.observer_result,d.prior_observation.pin)&&eq(a.custody,d.prior_custody.pin),"Exact adopted original observer and custody");
 must(r.original_evidence_checkpoint===a.physical_checkpoint.commit&&eq(r.original_evidence_checkpoint_readback,d.prior_physical_readback.pin)&&eq(d.prior_member_readback.pin,a.binary_full_readback)&&eq(d.prior_member_readback.data.physical_stage_readback,d.prior_physical_readback.pin)&&eq(p.binary_full_readback,{prior159:old.binary_full_readback,native22:a.binary_full_readback}),"Complete retained and current byte custody");
 must(eq(r.execution,{current_observer_invocations:1,current_complete_observer_results:1,current_adopter_invocations:1,current_complete_adopter_results:1,current_original_job_log_requests:1,old_source_replays:0,old_driver_replays:0,old_original_endpoint_requests:0}),"Distinct exact current execution accounting");
 must(eq(a.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1})&&a.actual_observer_invocations===1&&a.complete_results===1&&a.original_job_log_requests===1,"One awaited current complete observer");
 for(const n of [21,20,19,18,17,16])must(eq(a["prior_native"+n+"_observer_execution"],d["native"+n+"_adoption"].data.observer_execution)&&eq(a["prior_native"+n+"_ratification"],m.baseline["native"+n+"_ratification"]),"Exact prior execution "+n);
 must(eq(a.prior_native16_observer_error_history,m.baseline.native16_observer_error_history),"Native16 host-error preserved");
 const rb=d.authority_checkpoint_readback.data;
 must(/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&rb.commit===d.authority_checkpoint&&rb.status==="ALL_PATHS_MATCH"&&rb.mismatches===0&&Number.isSafeInteger(rb.paths)&&rb.paths>0&&rb.checks.length===rb.paths&&rb.checks.every(x=>x.matched),"Complete current authority publication");
 for(const w of [d.actual162,d.current1078,d.native22_adoption,d.native22_ratification])must(rb.checks.some(x=>x.sha===w.pin.git_blob&&x.matched),"Physical authority identity");
 return{adoption:a,ratification:r,providers:p,current:c,ids};
}

function buildNative23Manifest(d,H){
 const same=(a,b)=>H.equal(a,b),must=(v,m)=>{if(!v)throw Error(m)},at=(v,p)=>p.reduce((x,k)=>x[k],v);
 must(d.targets.length===3,"Exactly the fixed three fresh sources");
 const old=d.prior_manifest.data,providers=d.actual162.data.providers,ids=d.current1078.data.excluded_source_ids;
 must(providers.length===162&&providers.reduce((n,p)=>n+p.object.bytes,0)===84308200,"Exact current159 baseline");
 must(ids.length===1078&&new Set(ids).size===1078,"Exact current1078 exclusion set");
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
 const verified=validateNative22Authority(d,H),ad=verified.adoption,m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE23_MANIFEST_V1";m.status="FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native23";m.workflow_path=".github/workflows/research-494839-finite196-native23-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.baseline.actual162=d.actual162.pin;m.baseline.native22_adoption=d.native22_adoption.pin;m.baseline.current1078=d.current1078.pin;m.baseline.native22_ratification=d.native22_ratification.pin;
 m.baseline.native22_member_readback=ad.binary_full_readback;m.baseline.native22_raw_evidence_checkpoint=ad.physical_checkpoint.commit;
 m.baseline.native22_raw_evidence_checkpoint_readback=d.prior_physical_readback.pin;
 m.baseline.native22_adoption_checkpoint=d.authority_checkpoint;m.baseline.native22_adoption_checkpoint_readback=d.authority_checkpoint_readback.pin;
 m.current_consumption={authority:d.current1078.pin,count:1078,excluded_source_ids:ids};m.build_order=build;m.public_type_audits_by_module=drivers;
 m.counts={copied_providers:providers.length,copied_object_bytes:providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:build.length,source_bytes:build.reduce((n,t)=>n+t.source.bytes,0),drivers:build.length,driver_bytes:build.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:build.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:build.reduce((n,t)=>n+t.audits.length,0)};
 must(same(m.counts,{copied_providers:162,copied_object_bytes:84308200,new_sources:3,source_bytes:22305,drivers:3,driver_bytes:3372,public_types:8,ordered_audits:7}),"Exact TwoCellGrowth, PrimitiveTwoObstruction, and DistinctTrace25 cohort");
 m.current_parent_qualification=d.current_parent_qualification.pin;
 m.qualification="Only the fixed three distinct peer-closed fresh source identities and exact complete imported-type drivers may execute. All162 admitted providers are copied with their complete original scopes; first159 rows and held BaseSafety separate source/type origins remain literal. Native22 admitted repaired Trace, previously uninvoked ActualEntry and SignFlip; all three were consumed and its rejected, uninvoked, unresolved and no-entry lists are empty. Native21 mixed history and all older actual scopes remain separate and literal, including Native16 observer2/complete1 and its host-error record. The fresh topological order is TwoCellGrowth, PrimitiveTwoObstruction, DistinctTrace25. Original source/type/runtime/object/axiom gates remain unchanged. No prior provider, source, driver or original-result replay is authorized.";
 return m;
}
