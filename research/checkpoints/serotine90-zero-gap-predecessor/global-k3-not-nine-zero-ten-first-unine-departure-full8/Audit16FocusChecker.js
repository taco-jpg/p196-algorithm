function checkZeroTenFirstUNineAudit16Expectation433(F){
 const A=F.audit.body,starts=Array.from(A.matchAll(/^example\b/gm),m=>m.index);
 const b=A.slice(starts[1],starts[2]),colon=b.indexOf(" :\n"),assign=b.indexOf(" :=\n");
 const actual=b.slice(colon+3,assign).trim();
 const pass=actual===F.corrected_expectation.body;
 return {schema:"p196-zero-ten-first-unine-audit16-focus-checks433-v1",status:pass?"PASS_FOCUSED_EXPECTATION":"FAIL_FOCUSED_EXPECTATION",observations:[{id:"audit-full-type:16",pass}],counts:{total:1,passed:pass?1:0,failed:pass?0:1},first_result:F.first_result,selected_source:F.selected_source,selected_audit:F.audit.record,qualification:"Only the one failed full16 indentation expectation is compared. No passed predicate, source gate, or Lean proof is rerun.",execution:{whole_replay:0,ancestor_gate:0,native:0,finite_enumeration:0}};
}