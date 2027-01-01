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