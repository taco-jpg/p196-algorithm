function verifyQ15ExplanationCorrection(input,U){
 const checks=[],add=(name,pass)=>checks.push({name,pass:pass===true});
 const rec=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const w=k=>input.pool[input.roles[k]],j=k=>JSON.parse(w(k).body);
 const old=j("first_result"),m=j("map");
 const D=Function(w("parser").body+";return parseDH16Declaration;")();
 const h=m.new_helpers.find(x=>x.name==="q15_a_five"),d=D(w("source").body,"q15_a_five");
 add("exact original failed result retained",rec(w("first_result").body).computed_git_blob==="330b537900e9fec3e96bc84f4ad1d7a3eb715eeb"&&old.passed===257&&old.failed===1&&old.check_count===258);
 add("only failed observation selected",same(old.checks.filter(x=>!x.pass).map(x=>x.name),["bounded helper q15_a_five"]));
 add("exact selected source and audit unchanged",rec(w("source").body).computed_git_blob==="49fa4d71d1cd79b90e83fe72649baa1b861953b2"&&rec(w("audit").body).computed_git_blob==="550e9732c580640a7b7e53cb0da79550fe6e1c86");
 add("whole helper declaration unchanged",h.declaration===d.declaration&&h.header===d.header&&h.result===d.result&&h.proof===d.proof);
 const nat=d.args.filter(x=>!x.startsWith("h")&&!x.startsWith("_h"));
 add("original numeric bound and argument identity retained",nat.length<=5&&same(nat,h.nat_parameters)&&same(nat,["a"]));
 add("short exact explanation is substantively complete",h.manual_assessment==="A_X+8=13 gives A_X5."&&d.header==="(a : Nat) (h : a+8=13)"&&d.result==="a=5");
 add("original threshold and complete checker preserved",w("original_checker").body.includes('x.manual_assessment.length>40')&&rec(w("original_checker").body).computed_git_blob==="5316044e2c22939a41d5e4f942e79b18b60c8cfc");
 add("no previous passing observation rerun",input.mode==="ONLY_FAILED_EXPLANATION_LENGTH_PREDICATE"&&input.original_input_record.computed_git_blob==="7ae24495d504846f9f7fc5124bc0fb92d32422a2"&&input.original_passing_observations_replayed===0);
 add("source-only qualification",input.native===0&&input.finite_search===0&&input.old_gate_replay===0&&input.selected_edits===0);
 const passed=checks.filter(x=>x.pass).length,failed=checks.length-passed;
 return{schema:"p196-r179-stripstates436-q15-explanation-correction-checks-v1",status:failed?"FAIL_FOCUSED_SOURCE_METADATA":"PASS_FOCUSED_SOURCE_METADATA_SELECTED_UNCHANGED",check_count:checks.length,passed,failed,checks,original_observations:258,original_passed:257,original_failed:1,effective_resolved_original_observations:failed?257:258,selected:old.selected,full_gate_replayed:false,native:0,finite_search:0,selected_edits:0};
}