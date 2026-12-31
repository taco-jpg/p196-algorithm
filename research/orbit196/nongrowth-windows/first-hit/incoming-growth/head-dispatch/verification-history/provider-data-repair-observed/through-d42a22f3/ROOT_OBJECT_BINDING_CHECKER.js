function bindObservedProviderRows(cap,cfg,H){
 const checks=[],eq=(a,b)=>H.canon(a)===H.canon(b),C=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 C("twenty original source and accepted native authority bindings",cap.objects.every((r,j)=>eq(r.original_source,cfg.requested[j].original_source)&&eq(r.original_native_authority,cfg.requested[j].original_native_authority)));
 C("twenty original archive and member selection bindings",cap.objects.every((r,j)=>r.archive_id===cfg.requested[j].archive_id&&r.member_selection_rule===cfg.requested[j].member_selection&&r.original_recorded_member===cfg.requested[j].recorded_member&&r.candidate_count===1&&r.binding_match===true));
 C("recorded exact members preserved",cap.objects.filter(r=>r.member_selection_rule==="EXACT_RECORDED_MEMBER").every(r=>r.exact_member===r.original_recorded_member));
 C("suffix members observed under module path",cap.objects.filter(r=>r.member_selection_rule!=="EXACT_RECORDED_MEMBER").every(r=>r.exact_member.endsWith(r.module.replaceAll(".","/")+".olean")));
 C("all twenty modes explicitly distinguished",cap.objects.every(r=>r.original_native_filesystem_mode==="UNRECORDED_NOT_INFERRED_FROM_ZIP"&&r.current_restoration_permissions===420&&r.current_restoration_mode_basis==="EXPLICIT_CURRENT_DESTINATION_CHOICE_0644"));
 C("all twenty observations no provider execution",cap.objects.every(r=>r.provider_compile===0&&r.provider_replay===0&&r.mathematical_credit===0));
 C("exact selection partition",eq(Object.fromEntries(Object.keys(cfg.archives).map(k=>[k,cap.objects.filter(r=>r.archive_id===k).length])),{eight:6,r11_objects:9,r1_initial:4,r1_continuation2:1}));
 C("raw byte total unchanged",cap.objects.reduce((n,r)=>n+r.raw_pin.bytes,0)===11327072);
 return checks;
}