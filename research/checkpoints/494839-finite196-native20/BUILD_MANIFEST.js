function validateNative19Authority(d,H){
 const eq=H.equal,must=(x,s)=>{if(!x)throw Error(s);},m=d.prior_manifest.data,a=d.native19_adoption.data,r=d.native19_ratification.data,p=d.actual155.data,old=d.actual153.data,c=d.current1069.data;
 for(const w of [d.actual155,d.current1069,d.native19_adoption,d.native19_ratification,d.actual153,d.current1066,d.authority_checkpoint_readback])must(eq(H.textPin(w.raw),w.pin),"Whole authority bytes");
 must(p.schema==="P196_ACTUAL155_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE19_PARTITION_ADOPTED","Actual155 schema/status");
 must(eq(p.retained_actual153,d.actual153.pin)&&eq(p.adoption,d.native19_adoption.pin)&&eq(p.current1069,d.current1069.pin),"Provider authority joins");
 must(p.providers.length===155&&eq(p.providers.slice(0,153),old.providers)&&eq(p.providers.slice(153),a.source_and_type_admissions),"First153 literal plus exact two admissions");
 must(eq(p.counts,{prior_qualified:153,new_source_and_type_admissions:2,providers:155,total_object_bytes:82804432,new_object_bytes:558448,new_public_types:7,new_ordered_audits:4})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===82804432,"Exact admitted byte/type scope");
 must(a.schema==="P196_FINITE196_NATIVE19_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE19_PARTITION"&&eq(a.findings,[])&&a.complete_batch===true&&a.comparisons===571,"Complete Native19 actual partition");
 must(eq(a.origin,{run_id:53186712915,job_id:164702533899,head:"58fb05e2058db03b21d65720f73928dd20916d20",stage:"16c278304e17edd83552dd7cf609c65587ddd705",attempt:1,run_number:1}),"Original Native19 origin");
 must(a.original_provider_count===153&&a.provider_count_after_admission===155&&a.new_original_object_bytes===558448&&a.provider_recompilations===0&&a.prior_provider_scopes_unchanged===true,"Original source/type scope");
 must(eq(a.prior_actual153,d.actual153.pin)&&eq(a.prior_adoption,d.native18_adoption.pin)&&eq(a.prior_held_base_safety_adoption,m.baseline.held_base_safety_adoption)&&eq(a.prior_native12_adoption,m.baseline.native12_adoption),"Separate prior authorities");
 must(a.source_and_type_admissions.length===2&&a.consumed.length===3&&a.rejected_sources.length===1&&eq(a.uninvoked,[])&&eq(a.unresolved_sources,[])&&eq(a.no_source_entry,[]),"Two admitted three consumed one rejected zero uninvoked");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_REJECTED"]),"Exact previous dispositions");
 for(let i=0;i<3;i++){const x=a.consumed[i],t=m.build_order[i];must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&x.consumed===true,"Exact consumed source "+i);}
 for(let i=0;i<2;i++){const x=a.source_and_type_admissions[i],t=m.build_order[i];must(x.module===t.module&&eq(x.source,t.source)&&eq(x.driver,t.public_type_audit.source)&&eq(x.source_API,t.api)&&eq(x.source_peer,t.peer)&&eq(x.imports,t.imports)&&x.public_types===t.public_type_audit.public_type_count&&eq(x.ordered_source_audits,t.audits)&&eq(x.ordered_type_audits,t.public_type_audit.audits),"Exact admitted complete source/type/API "+i);}
 must(a.source_and_type_admissions.reduce((n,x)=>n+x.public_types,0)===7&&a.source_and_type_admissions.reduce((n,x)=>n+x.ordered_source_audits.length,0)===4,"Seven full types and four audits");
 const rejected=a.rejected_sources[0];must(rejected.index===2&&eq(rejected.source,m.build_order[2].source)&&rejected.status==="SOURCE_REJECTED"&&rejected.consumed===true&&rejected.admitted===false,"Old Scalar is consumed and unqualified");
 const ids=[...new Set([...d.current1066.data.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1069_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1069"&&c.count===1069&&new Set(ids).size===1069&&eq(c.excluded_source_ids,ids)&&eq(c.prior_context,d.current1066.pin)&&c.prior_count===1066&&c.entered_native19_count===3&&eq(c.entered_native19,a.consumed)&&eq(c.native19_adoption,d.native19_adoption.pin)&&eq(c.native19_observation,a.observer_result)&&eq(c.native19_inventory,a.inventory)&&eq(c.native19_uninvoked,[])&&eq(c.native19_unresolved,[])&&eq(c.native19_no_source_entry,[]),"Current1069 exact original consumed union");
 must(r.schema==="P196_FINITE196_NATIVE19_ROOT_RATIFICATION_V1"&&r.status==="ADOPTED_ACTUAL_SOURCE_AND_FULL_TYPE_RESULTS"&&eq([r.adoption,r.providers,r.current],[d.native19_adoption.pin,d.actual155.pin,d.current1069.pin])&&eq(r.prior_providers,d.actual153.pin)&&r.first153_rows_literal===true,"Exact Root ratification");
 must(eq(r.counts,{prior_providers:153,admitted:2,providers:155,entered:3,rejected:1,uninvoked:0,unresolved:0,no_source_entry:0,exclusions:1069,new_public_types:7,new_ordered_audits:4})&&r.total_object_bytes===82804432&&eq(r.uninvoked_sources,[]),"Exact ratified scope and empty uninvoked");
 for(const [x,y]of [["origin","origin"],["observer","observer"],["observation","observer_result"],["observer_peer","observer_peer"],["member_readback","binary_full_readback"],["custody","custody"]])must(eq(r[x],a[y]),"Exact original evidence "+x);
 must(r.physical_evidence_checkpoint===a.physical_checkpoint.commit&&eq(p.binary_full_readback,{prior153:old.binary_full_readback,native19:a.binary_full_readback}),"Complete retained and current byte custody");
 must(eq(r.execution,{current_observer_invocations:1,current_complete_observer_results:1,current_adopter_invocations:1,current_original_job_log_requests:1,prior_native18_observer_invocations:1,prior_native18_complete_observer_results:1,prior_native17_observer_invocations:1,prior_native17_complete_observer_results:1,prior_native16_observer_invocations:2,prior_native16_complete_observer_results:1,native_replays:0,provider_reexecution:0}),"Distinct exact execution accounting");
 must(eq(a.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1})&&a.actual_observer_invocations===1&&a.complete_results===1&&a.original_job_log_requests===1,"One awaited current complete observer");
 for(const n of [18,17,16])must(eq(a["prior_native"+n+"_observer_execution"],d["native"+n+"_adoption"].data.observer_execution)&&eq(a["prior_native"+n+"_ratification"],m.baseline["native"+n+"_ratification"]),"Exact prior execution "+n);
 must(eq(a.prior_native16_observer_error_history,m.baseline.native16_observer_error_history),"Native16 host-error preserved");
 const rb=d.authority_checkpoint_readback.data;must(/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&rb.commit===d.authority_checkpoint&&rb.status==="ALL_PATHS_MATCH"&&rb.mismatches===0&&rb.paths===85&&rb.checks.length===85&&rb.checks.every(x=>x.matched),"CP703 full authority publication");
 for(const w of [d.actual155,d.current1069,d.native19_adoption,d.native19_ratification])must(rb.checks.some(x=>x.sha===w.pin.git_blob&&x.matched),"Physical authority identity");
 return{adoption:a,ratification:r,providers:p,current:c,ids};
}

function buildNative20Manifest(d,H){
 const same=(a,b)=>H.equal(a,b),must=(v,m)=>{if(!v)throw Error(m)},at=(v,p)=>p.reduce((x,k)=>x[k],v);
 must(d.targets.length===3,"Exactly the fixed three fresh sources");
 const old=d.prior_manifest.data,providers=d.actual155.data.providers,ids=d.current1069.data.excluded_source_ids;
 must(providers.length===155&&providers.reduce((n,p)=>n+p.object.bytes,0)===82804432,"Exact current155 baseline");
 must(ids.length===1069&&new Set(ids).size===1069,"Exact current1069 exclusion set");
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
 const verified=validateNative19Authority(d,H),ad=verified.adoption,m=JSON.parse(JSON.stringify(old));
 m.schema="P196_FINITE196_NATIVE20_MANIFEST_V1";m.status="FIXED_FRESH_SOURCES_READY_FOR_DISTINCT_CONTROL_REVIEW";
 m.checkpoint_root="research/checkpoints/494839-finite196-native20";m.workflow_path=".github/workflows/research-494839-finite196-native20-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.baseline.actual155=d.actual155.pin;m.baseline.native19_adoption=d.native19_adoption.pin;m.baseline.current1069=d.current1069.pin;m.baseline.native19_ratification=d.native19_ratification.pin;
 m.baseline.native19_member_readback=ad.binary_full_readback;m.baseline.native19_raw_evidence_checkpoint=ad.physical_checkpoint.commit;
 m.baseline.native19_adoption_checkpoint=d.authority_checkpoint;m.baseline.native19_adoption_checkpoint_readback=d.authority_checkpoint_readback.pin;
 m.current_consumption={authority:d.current1069.pin,count:1069,excluded_source_ids:ids};m.build_order=build;m.public_type_audits_by_module=drivers;
 m.counts={copied_providers:providers.length,copied_object_bytes:providers.reduce((n,p)=>n+p.object.bytes,0),new_sources:build.length,source_bytes:build.reduce((n,t)=>n+t.source.bytes,0),drivers:build.length,driver_bytes:build.reduce((n,t)=>n+t.public_type_audit.source.bytes,0),public_types:build.reduce((n,t)=>n+t.public_type_audit.public_type_count,0),ordered_audits:build.reduce((n,t)=>n+t.audits.length,0)};
 must(same(m.counts,{copied_providers:155,copied_object_bytes:82804432,new_sources:3,source_bytes:17651,drivers:3,driver_bytes:3881,public_types:7,ordered_audits:7}),"Exact fixed ScalarRepair,EscapeAllFrames,ZeroEntryObstruction cohort");
 m.current_parent_qualification=d.current_parent_qualification.pin;
 m.qualification="Only repaired ScalarEscape,EscapeAllFrames and ZeroEntryObstruction with their exact complete imported-type drivers may execute. All155 adopted providers retain original source/object/type scopes and are copied without recompilation; first153 rows, including held BaseSafety's separate source and corrected-type origins, remain literal. Native19 admitted only Canonical and RootCertificate; its rejected old Scalar source is consumed and unqualified, with zero uninvoked sources. Native19,18,17 observer1/complete1 and older Native16 observer2/complete1 with host-error history remain distinct. Original definitions/checker stay literal; no prior source,type,provider,original endpoint or observer replay. EscapeTrace and further follow-ons are outside this fixed cohort.";
 return m;
}
