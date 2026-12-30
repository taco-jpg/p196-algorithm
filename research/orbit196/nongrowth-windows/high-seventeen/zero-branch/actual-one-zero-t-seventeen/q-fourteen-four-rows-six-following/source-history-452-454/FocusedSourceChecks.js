function checkActualQ14SixPrivateProofFocused433(I,U){
 const checks=[],req=(name,pass)=>checks.push({name,pass:!!pass});
 const source=I.source.body,name="scalar_actual_guard_twenty_two";
 const m=new RegExp("private theorem "+name+"\\b").exec(source);
 if(!m)throw Error("missing selected helper");
 const t=source.slice(m.index),r=/\n(?:private (?:theorem|def)|theorem |\/--)/g;r.lastIndex=1;
 const e=r.exec(t),block=t.slice(0,e?e.index:t.length).trimEnd()+"\n";
 req("selected-helper-whole-block-unchanged",block===I.expected_helper);
 req("mirror-helper-omega",block.split(":= by")[1].trim()==="omega");
 const q=I.qualification;
 req("failed-parser-tail-is-only-following-documentation",
 q.original_parsed_proof==="omega\n\n/-- Original13, whole NoFourteen, four column21 rows, and the guarded S21=6 successor. -/"&&
 source.includes(block+"\n/-- Original13, whole NoFourteen, four column21 rows, and the guarded S21=6 successor. -/")&&
 q.source_changes===0&&q.audit_changes===0);
 return {schema:"p196-currentgaps-actual13-q14-four-row-six-focused-proof-checks-v1",
 status:checks.every(x=>x.pass)?"PASS_FOCUSED_SOURCE_ONLY":"FAIL_FOCUSED_SOURCE_ONLY",
 checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),
 closes_original_observation:"mirror-helper-omega",first_result:I.qualification.first_checks,
 selected_source:I.source.record,selected_audit:I.audit.record,
 whole_comparison_replay:0,corrected_main_invocations:0,native:0};
}
