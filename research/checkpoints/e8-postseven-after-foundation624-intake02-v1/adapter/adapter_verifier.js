function VerifyPostSevenAdapter(inputs,H,G){
 const checks=[];function ck(id,ok,actual=null,expected=null){checks.push({id,pass:!!ok,actual,expected});if(!ok)throw Error(id);}
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 for(const [role,x] of Object.entries(inputs)){ck("full_identity:"+role,eq(G.textPin(x.text),x.pin),G.textPin(x.text),x.pin);}
 const src=inputs.adapter.text,base=inputs.source_baseline.text;
 const generate=eval("("+inputs.generator.text+")"),parse=eval("("+inputs.parser.text+")");
 const inv=JSON.parse(inputs.inverse.text),profiles=JSON.parse(inputs.profile_authority.text);
 const produced=generate(base,inputs.carry_template.text,profiles);
 ck("complete_forward_source",produced.source===src);
 ck("all_seven_forward_groups",eq(produced.groups,inv.groups));
 ck("group_count",produced.groups.length===7,produced.groups.length,7);
 let back=src;
 for(const g of [...produced.groups].reverse()){const count=back.split(g.after).length-1;ck("reverse_count:"+g.name,count===g.count,count,g.count);back=back.split(g.after).join(g.before);}
 ck("complete_reverse_source",back===base);
 const cur=parse(src,G),old=parse(base,G),api=JSON.parse(inputs.author_api.text),peerAPI=JSON.parse(inputs.peer_api.text);
 ck("all_current_declarations",eq(api.complete_declarations,cur));ck("all_old_declarations",eq(api.baseline_declarations,old));
 ck("baseline_definition_count",old.length===44,old.length,44);ck("current_definition_count",cur.length===46,cur.length,46);
 let same=0;for(const x of old){const y=cur.find(q=>q.name===x.name);ck("inherited_exists:"+x.name,!!y);ck("header_exact:"+x.name,x.header===y.header);if(x.definition===y.definition)same++;
   const peer=peerAPI.definitions.find(q=>q.name===x.name);ck("peer_full_before:"+x.name,eq(peer.before,x));ck("peer_full_after:"+x.name,eq(peer.after,y));}
 ck("unchanged_complete_bodies",same===41,same,41);
 for(const x of cur){ck("header_contained:"+x.name,x.definition_start_utf16===x.header_start_utf16&&x.definition_start_utf16<=x.header_end_utf16&&x.header_end_utf16<=x.definition_end_utf16);
  ck("header_text:"+x.name,src.slice(x.header_start_utf16,x.header_end_utf16)===x.header);ck("body_text:"+x.name,src.slice(x.definition_start_utf16,x.definition_end_utf16)===x.definition);
  ck("definition_pin:"+x.name,eq(G.textPin(x.definition),x.definition_pin));}
 ck("only_three_changed",eq(produced.changed,["parent_recovered","_parent_reuse_profile","_recover_original_parent_context"]));
 ck("only_two_new",eq(produced.new_functions,["prior_df79_helper","_df79_parent_reuse_profile"]));
 const start=src.indexOf("DF79_PARENT_PROFILES = ")+23,end=src.indexOf("\nFOREST = {",start);
 ck("profile_table_located",start>=23&&end>start);const table=JSON.parse(src.slice(start,end));
 ck("exact_two_profile_keys",eq(Object.keys(table).sort(),profiles.profiles.map(p=>p.source_plan.sha256).sort()));
 ck("generator_profile_table",eq(table,produced.table));
 for(const p of profiles.profiles){const a=table[p.source_plan.sha256];for(const [key,value] of Object.entries({
 profile:p.profile,source_plan_bytes:p.source_plan.bytes,intake_receipt_sha256:p.intake_receipt.sha256,intake_receipt_bytes:p.intake_receipt.bytes,
 modules_sha256:p.modules.sha256,modules_bytes:p.modules.bytes,pairs:p.accepted_pair_count,accepted_target_count:p.accepted_target_count,reused_existing_pair_count:p.reused_existing_pair_count,
 serial_native_edges:p.serial_native_edges,maximum_effective_ancestry_depth:p.maximum_effective_ancestry_depth,parent_intake_receipt_sha256:p.parent_receipt_sha256,ancestry:p.ancestry
 })){ck("profile:"+p.profile+":"+key,eq(a[key],value));}}
 ck("no_carry_selector",!Object.hasOwn(table,profiles.comparison_only.plan.sha256));
 ck("original_df79_pinned",src.includes('PRIOR_DF79_SHA = "'+inputs.source_baseline.pin.sha256+'"')&&src.includes('PRIOR_DF79_BYTES = '+inputs.source_baseline.pin.bytes));
 ck("adjacent_df79_name",src.includes('PRIOR_DF79_FILENAME = "intake_after_scalar_moving622_df79_history.py"'));
 ck("old_c458_pin",src.includes(inputs.historical.pin.sha256)&&base.includes(inputs.historical.pin.sha256));
 const ob=JSON.parse(inputs.obligations.text);ck("18_obligations",ob.obligations.length===18,ob.obligations.length,18);
 for(let i=0;i<18;i++){const o=ob.obligations[i];ck("obligation_id:"+i,o.id==="O"+String(i+1).padStart(2,"0"));ck("obligation_status_preserved:"+o.id,o.review_status===api.control_obligations[i].source_review_status);
 for(const f of o.current_complete_function_bindings||[]){const d=cur.find(x=>x.name===f.name);ck("obligation_complete_binding:"+o.id+":"+f.name,!!d&&eq(d.definition_pin,f.definition_pin)&&d.definition_start_utf16===f.start_utf16&&d.definition_end_utf16===f.end_utf16);}}
 const approval=JSON.parse(inputs.foundation_admission.text);ck("selected_foundation_only",approval.status==="ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_FOUNDATION");
 ck("selected_foundation_map",approval.actual.map.sha256===table[profiles.profiles[0].source_plan.sha256].modules_sha256);
 ck("original_41_bodies_inherited",same===41);ck("no_runtime_execution_claim",api.qualifications.runtime_performance_unmeasured===true&&api.qualifications.actual_PostSeven625===null&&api.qualifications.first_activation===null);
 return {schema:"p196.e8-postseven-intake02.adapter-author-checks.v1",status:"PASS_EXACT_REPRODUCTION_AND_INTERFACE_SOURCE_ONLY",source:inputs.adapter.pin,checks,pass:checks.length,fail:0,source_peer_reused:JSON.parse(inputs.peer_handoff.text).status,runtime_controls:"PENDING",runtime_performance:"UNMEASURED",proof_invocations:0,original_or_opaque_reads:0};
}
