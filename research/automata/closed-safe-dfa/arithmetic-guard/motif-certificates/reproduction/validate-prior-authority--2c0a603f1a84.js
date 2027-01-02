function validateNative21Authority(d,H){
 const eq=H.equal,must=(x,s)=>{if(!x)throw Error(s);},m=d.prior_manifest.data,a=d.native21_adoption.data,r=d.native21_ratification.data,p=d.actual159.data,old=d.actual156.data,c=d.current1075.data;
 for(const w of [d.actual159,d.current1075,d.native21_adoption,d.native21_ratification,d.actual156,d.current1071,d.authority_checkpoint_readback])must(eq(H.textPin(w.raw),w.pin),"Whole authority bytes");
 must(p.schema==="P196_ACTUAL159_QUALIFIED_PROVIDER_TABLE_V1"&&p.status==="ACTUAL_COMPLETE_FINITE196_NATIVE21_PARTITION_ADOPTED","Actual159 schema/status");
 must(eq(p.retained_actual156,d.actual156.pin)&&eq(p.adoption,d.native21_adoption.pin)&&eq(p.current1075,d.current1075.pin),"Provider authority joins");
 must(p.providers.length===159&&eq(p.providers.slice(0,156),old.providers)&&eq(p.providers.slice(156),a.source_and_type_admissions),"First156 literal plus exact three admissions");
 must(eq(p.counts,{prior_qualified:156,new_source_and_type_admissions:3,providers:159,total_object_bytes:83752408,new_object_bytes:752584,new_public_types:7,new_ordered_audits:7})&&p.providers.reduce((n,x)=>n+x.object.bytes,0)===83752408,"Exact admitted byte/type scope");
 must(a.schema==="P196_FINITE196_NATIVE21_ROOT_ADOPTION_V1"&&a.status==="VERIFIED_COMPLETE_NATIVE21_PARTITION"&&eq(a.findings,[])&&a.complete_batch===true&&a.comparisons===756,"Complete Native21 actual partition");
 must(eq(a.origin,{run_id:53194254423,job_id:164726450131,head:"2fde3980317d01934fd35259492d77127cd87a34",stage:"f773d151d1600c04a0cd13334c9c0b47167dc54e",attempt:1,run_number:1}),"Original Native21 origin");
 must(a.original_provider_count===156&&a.provider_count_after_admission===159&&a.new_original_object_bytes===752584&&a.provider_recompilations===0&&a.prior_provider_scopes_unchanged===true,"Original source/type scope");
 must(eq(a.prior_actual156,d.actual156.pin)&&eq(a.prior_adoption,d.native20_adoption.pin)&&eq(a.prior_held_base_safety_adoption,m.baseline.held_base_safety_adoption)&&eq(a.prior_native12_adoption,m.baseline.native12_adoption),"Separate prior authorities");
 must(a.source_and_type_admissions.length===3&&a.consumed.length===4&&a.rejected_sources.length===1&&a.uninvoked.length===1&&eq(a.unresolved_sources,[])&&eq(a.no_source_entry,[]),"Three admitted four consumed one rejected one uninvoked");
 must(eq(a.source_dispositions.map(x=>x.status),["SOURCE_REJECTED","EXPLICIT_UNINVOKED","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE","SOURCE_AND_TYPE_PASS_CANDIDATE"]),"Exact previous dispositions");
 for(let i=0;i<5;i++){const x=a.source_dispositions[i],t=m.build_order[i];must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&x.consumed===(i!==1),"Exact original source disposition "+i);}
 must(eq(a.consumed,a.source_dispositions.filter(x=>x.consumed))&&eq(a.consumed.map(x=>x.index),[0,2,3,4]),"Only actual entered source identities");
 const expectedObjects=[
  ["2fb6751a8ee962375684dbadeff64e10a07dc7e6",490368,"e9f8ac539961b98b98f46c4748633dc9404c19765ee38b2d1d521285c25def59"],
  ["615f1e895c601a1d57dc40c641eabdf88c0d7aa1",207768,"09a925ea3736d7c5e86f5b884e0c909862d453f3236ecec48b130e637378a46a"],
  ["35568c5c90b241bf1ff0206f7a08b1c96860d506",54448,"4f7ce1b90338b89c4c5af4b5836d94d264a23c70884c44f255c07da94086b527"]
 ];
 for(let j=0;j<3;j++){const x=a.source_and_type_admissions[j],i=[2,3,4][j],t=m.build_order[i],z=expectedObjects[j];
  must(x.index===i&&x.module===t.module&&eq(x.source,t.source)&&eq(x.driver,t.public_type_audit.source)&&eq(x.source_API,t.api)&&eq(x.source_peer,t.peer)&&eq(x.imports,t.imports)&&x.public_types===t.public_type_audit.public_type_count&&eq(x.ordered_source_audits,t.audits)&&eq(x.ordered_type_audits,t.public_type_audit.audits)&&eq(x.original_run,a.origin),"Exact admitted complete source/type/API "+i);
  must(eq(x.object,{git_blob:z[0],bytes:z[1],sha256:z[2]}),"Exact original admitted object "+i);
 }
 must(eq(a.source_and_type_admissions.map(x=>x.public_types),[5,1,1])&&eq(a.source_and_type_admissions.map(x=>x.ordered_source_audits.length),[5,1,1]),"Exact seven complete types and audits");
 const rejected=a.rejected_sources[0],untouched=a.uninvoked[0];
 must(rejected.index===0&&eq(rejected.source,m.build_order[0].source)&&rejected.status==="SOURCE_REJECTED"&&rejected.consumed===true&&rejected.admitted===false&&rejected.source.git_blob==="632b057b73ea69c1a96ca35df6de3664f65d1dd3","Old Trace consumed and unqualified");
 must(eq(untouched,a.source_dispositions[1])&&untouched.index===1&&untouched.status==="EXPLICIT_UNINVOKED"&&untouched.consumed===false&&untouched.source.git_blob==="1846e2aa5790f1e9002725ce1625bd09feff71b2","Unchanged ActualEntry explicitly uninvoked");
 const ids=[...new Set([...d.current1071.data.excluded_source_ids,...a.consumed.map(x=>x.source.git_blob)])].sort();
 must(c.schema==="P196_CURRENT_ORIGINAL1075_CONSUMPTION_V1"&&c.status==="ROOT_ADOPTED_CURRENT_EXACT1075"&&c.count===1075&&new Set(ids).size===1075&&eq(c.excluded_source_ids,ids)&&eq(c.prior_context,d.current1071.pin)&&c.prior_count===1071&&c.entered_native21_count===4&&eq(c.entered_native21,a.consumed)&&eq(c.native21_adoption,d.native21_adoption.pin)&&eq(c.native21_observation,a.observer_result)&&eq(c.native21_inventory,a.inventory)&&eq(c.native21_uninvoked,a.uninvoked)&&eq(c.native21_unresolved,[])&&eq(c.native21_no_source_entry,[])&&!ids.includes(untouched.source.git_blob),"Current1075 exact consumed union retains unentered ActualEntry");
 must(r.schema==="P196_NATIVE21_ROOT_ACTUAL_ADOPTION_RATIFICATION_V1"&&r.status==="ROOT_RATIFIED_ACTUAL159_CURRENT1075"&&eq([r.adoption,r.providers,r.current],[d.native21_adoption.pin,d.actual159.pin,d.current1075.pin]),"Exact Root ratification");
 must(eq(r.prior,{providers:d.actual156.pin,current:d.current1071.pin,adoption:d.native20_adoption.pin,ratification:d.native20_ratification.pin}),"Exact retained prior authority");
 must(eq(r.counts,{providers:159,current_consumed:1075,new_admissions:3,new_consumed:4,new_full_types:7,new_ordered_audits:7,total_object_bytes:83752408,new_object_bytes:752584})&&eq(r.uninvoked_sources,a.uninvoked)&&eq(r.rejected_sources,a.rejected_sources),"Exact ratified admitted rejected and uninvoked scope");
 must(eq(r.admitted,a.source_and_type_admissions.map(x=>({module:x.module,source:x.source,object:x.object}))),"Exact ratified admission projection");
 for(const [x,y]of [["origin","origin"],["observation","observer_result"],["observer_peer","observer_peer"],["member_readback","binary_full_readback"]])must(eq(r[x],a[y]),"Exact original evidence "+x);
 must(eq(a.observer,d.prior_observer.pin)&&eq(a.observer_plan,d.prior_observer_plan.pin)&&eq(a.observer_result,d.prior_observation.pin)&&eq(a.custody,d.prior_custody.pin),"Exact adopted original observer and custody");
 must(r.original_evidence_checkpoint===a.physical_checkpoint.commit&&eq(r.original_evidence_checkpoint_readback,d.prior_physical_readback.pin)&&eq(d.prior_member_readback.pin,a.binary_full_readback)&&eq(d.prior_member_readback.data.physical_stage_readback,d.prior_physical_readback.pin)&&eq(p.binary_full_readback,{prior156:old.binary_full_readback,native21:a.binary_full_readback}),"Complete retained and current byte custody");
 must(eq(r.execution,{current_observer_invocations:1,current_complete_observer_results:1,current_adopter_invocations:1,current_complete_adopter_results:1,current_original_job_log_requests:1,old_source_replays:0,old_driver_replays:0,old_original_endpoint_requests:0}),"Distinct exact current execution accounting");
 must(eq(a.observer_execution,{actual_observer_invocations:1,complete_results:1,original_job_log_requests:1})&&a.actual_observer_invocations===1&&a.complete_results===1&&a.original_job_log_requests===1,"One awaited current complete observer");
 for(const n of [20,19,18,17,16])must(eq(a["prior_native"+n+"_observer_execution"],d["native"+n+"_adoption"].data.observer_execution)&&eq(a["prior_native"+n+"_ratification"],m.baseline["native"+n+"_ratification"]),"Exact prior execution "+n);
 must(eq(a.prior_native16_observer_error_history,m.baseline.native16_observer_error_history),"Native16 host-error preserved");
 const rb=d.authority_checkpoint_readback.data;
 must(/^[0-9a-f]{40}$/.test(d.authority_checkpoint)&&rb.commit===d.authority_checkpoint&&rb.status==="ALL_PATHS_MATCH"&&rb.mismatches===0&&Number.isSafeInteger(rb.paths)&&rb.paths>0&&rb.checks.length===rb.paths&&rb.checks.every(x=>x.matched),"Complete current authority publication");
 for(const w of [d.actual159,d.current1075,d.native21_adoption,d.native21_ratification])must(rb.checks.some(x=>x.sha===w.pin.git_blob&&x.matched),"Physical authority identity");
 return{adoption:a,ratification:r,providers:p,current:c,ids};
}
