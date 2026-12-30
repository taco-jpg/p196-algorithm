function review284Repair02(I,H,R){
 const rows=[],add=(id,ok,detail)=>rows.push({id,pass:!!ok,detail});
 const S=I.source.text,B=I.baseline.text,D=I.delta.json,A=I.audit.text;
 const occ=(s,t)=>s.split(t).length-1;
 add("exact_current_source",H.fingerprint(S).git_blob_sha1===D.candidate.git_blob_sha1,I.source.pin);
 add("exact_failed_source",H.fingerprint(B).git_blob_sha1===D.baseline.git_blob_sha1,I.baseline.pin);
 add("exact_full_audit",H.fingerprint(A).git_blob_sha1===D.unchanged_full_audit.git_blob_sha1,I.audit.pin);
 let forward=B;
 for(const g of D.groups){
   const n=occ(forward,g.before);
   add("forward_group_"+g.id,n===g.occurrences,{observed:n,expected:g.occurrences});
   if(n!==g.occurrences)throw Error("forward occurrence "+g.id);
   forward=forward.split(g.before).join(g.after);
 }
 add("whole_forward_equality",forward===S,{groups:D.groups.length});
 let inverse=S;
 for(const g of [...D.groups].reverse()){
   const n=occ(inverse,g.after);
   if(n!==g.occurrences)throw Error("inverse occurrence "+g.id);
   inverse=inverse.split(g.after).join(g.before);
 }
 add("whole_inverse_equality",inverse===B,{all_reverse_occurrences_exact:true});
 const declarations=s=>[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_]+)/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3]}));
 const old=declarations(B),now=declarations(S);
 const name="same_selected_five_fifteen_endpoint_exclusions";
 const before=R.declaration(B,name),after=R.declaration(S,name);
 add("public_entire_header_literal",before.header===after.header,{original_binders:before.groups.length,current_binders:after.groups.length});
 add("exact_original22",before.groups.length===22&&after.groups.length===22,{});
 add("public_result_ast_equal",JSON.stringify(before.resultAst)===JSON.stringify(after.resultAst),{});
 for(const d of old.filter(x=>x.private)){
   const b=R.declaration(B,d.name),s=R.declaration(S,d.name);
   add("old_private_exact_"+d.name,b.header===s.header&&b.body===s.body,{});
 }
 const bd=R.declaration(B,"FiveFifteenEndpointExclusions"),sd=R.declaration(S,"FiveFifteenEndpointExclusions");
 add("predicate_definition_entire_exact",bd.header===sd.header&&bd.body===sd.body,{});
 const newNames=now.filter(x=>!old.some(y=>y.name===x.name)).map(x=>x.name);
 add("one_new_private_helper",JSON.stringify(newNames)===JSON.stringify(["endpoint_teen_carry_one"])&&now.find(x=>x.name===newNames[0]).private,newNames);
 const helper=R.declaration(S,"endpoint_teen_carry_one");
 add("new_helper_nat_only",helper.header==="private theorem endpoint_teen_carry_one (n b : Nat)\n    (_lo : 13≤n) (_hi : n≤15) (_bit : b≤1) : (n+b)/10=1",helper.header);
 add("all_public_omega_removed",(before.body.match(/\bomega\b/g)||[]).length===29&&(after.body.match(/\bomega\b/g)||[]).length===0,{before:29,after:0});
 add("same_prefix_imports_namespaces_options",B.slice(0,B.indexOf("private theorem row_bit"))===S.slice(0,S.indexOf("private theorem row_bit")),{});
 add("same_query_suffix",B.slice(B.indexOf("#check"))===S.slice(S.indexOf("#check")),{});
 add("unchanged_200000_heartbeat",/set_option maxHeartbeats 200000\b/.test(S),{});
 add("same_parent_selection_and_clear",after.body.includes("have ret := parent.2 pOne qEleven uNine qFifteenBefore uFive qFive qFifteen\n  clear parent"),{});
 add("no_new_admission_primitive",!/\bsorry\b|\badmit\b|\baxiom\s|\bunsafe\b|\bnative_decide\b|\bimplemented_by\b/.test(R.strip(S)),{});
 const log=I.failed_log.text,F=I.root_failure.json,AR=I.author_record.json;
 add("complete_failed_log_identity",H.fingerprint(log).git_blob_sha1===F.complete_log.git_blob_sha1&&H.fingerprint(log).bytes===896,{});
 add("all_four_failed_log_headers_retained",(log.match(/: error:/g)||[]).length===4&&log.includes(":392:9:")&&log.includes(":220:55:")&&log.includes(":443:7:")&&log.includes(":444:14:"),{});
 add("actual_failed_tuple",F.head==="04b0767e79c99bfddf3d65c4492ea7862728816b"&&F.run_id===52792549387&&F.job_id===163409268119,{});
 add("failed_source_no_admission",F.source.git_blob_sha1===I.baseline.pin.git_blob_sha1&&F.accepted_modules.length===0,{});
 add("closed_whole_leaf_included",F.whole_runner_charge_seconds==="91.400324212"&&F.leaf_compile_seconds==="13.682320976"&&F.accounting.leaf_not_added_separately===true&&F.accounting.exact_total_seconds===null,{});
 add("author_bindings_current",AR.source.git_blob_sha1===I.source.pin.git_blob_sha1&&AR.delta.git_blob_sha1===I.delta.pin.git_blob_sha1&&AR.full_literal_audit.git_blob_sha1===I.audit.pin.git_blob_sha1,{});
 add("old_peer_reused_only",I.baseline_peer.json.comparison_count===20&&I.baseline_peer.json.assessment_count===8,{prior_checks_executed_now:0});
 add("api_le_add_right",I.nat_basic.text.includes("theorem le_add_right : ∀ (n k : Nat), n ≤ n + k"),{});
 add("api_add_le_add_right",I.nat_basic.text.includes("theorem add_le_add_right {n m : Nat} (h : n ≤ m) (k : Nat) : n + k ≤ m + k"),{});
 add("api_add_right_cancel",I.nat_basic.text.includes("theorem add_right_cancel {n m k : Nat} (h : n + m = k + m) : n = k"),{});
 add("api_div_eq_of_lt",I.nat_div.text.includes("theorem div_eq_of_lt (h₀ : a < b) : a / b = 0"),{});
 const cells=[];
 for(let n=13;n<=15;n++)for(let b=0;b<=1;b++)cells.push({kind:"new_nat_helper",n,b,value:Math.floor((n+b)/10),pass:Math.floor((n+b)/10)===1});
 for(const q of [17,18])for(const h of [0,1]){const value=(q+1)%10+(15+h)%10;cells.push({kind:"new_closed_B_bound",q,h,value,pass:13<=value&&value<=15});}
 add("new_closed_numeral_cells",cells.every(c=>c.pass),{count:cells.length,scope:"new helper and replacement closed B-bound only; no historical suite"});
 return {schema:"P196_SOURCE284_REPAIR02_INDEPENDENT_CURRENT_COMPARISONS_V1",reviewer:951,rows,count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),new_closed_cells:cells,old_suites_rerun:0,author60_rerun:0,native_executed:0};
}