function reviewBoundary(input) {
  const checks=[];
  function check(name,ok,detail){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
  check("exact_foundation_import",input.source.startsWith("import P196.Foundations.LychrelDigitSums\n"));
  for(const v of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])
    check("option_"+v,input.source.includes("set_option "+v));
  check("no_incomplete_or_native_proofs",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(input.source));
  check("six_exact_endpoints",JSON.stringify(input.endpoints.map(x=>[x.name,x.arguments]))===JSON.stringify([["scalar_boundary_rows",17],["strict_with_seven_lower",10],["selected_boundary_rows",9],["actual_boundary_rows",15],["matched_eight_predecessor_lower",12],["actual_matched_eight_strict",23]]));
  check("full_six_audits",(input.audit.match(/^example\b/gm)||[]).length===6&&(input.audit.match(/^#print axioms /gm)||[]).length===6);
  check("audit_rows_expanded",!input.audit.split(" := by")[0].includes("BoundaryRows x"));
  check("no_unbounded_simp_all",!input.source.includes("simp_all"));
  check("exact_source_end",input.source.endsWith("\nend P196.Direct196Nongrowth.OneLowTwoBackBoundary\n"));
  const rows=[[4,9,9,9,0,1,1],[6,14,9,9,1,1,1],[8,17,14,9,0,0,1],[8,17,15,10,0,1,0],[8,17,15,11,0,1,1],[8,18,17,14,1,1,0],[9,9,9,9,0,1,1]];
  for(const [i,r]of rows.entries()){const [x,y,z,q,e,t,p]=r;check("stated_row_"+i,Math.floor((x+e)/10)===0&&Math.floor((y+t)/10)===1&&Math.floor((z+p)/10)===1&&y===(x+1)%10+(x+e)%10&&z===y%10+(y+t)%10&&q===z%10+(z+p)%10&&[9,10,11,14].includes(q),{row:r,outgoing:[Math.floor((x+1)/10),Math.floor(y/10),Math.floor(z/10)]});}
  check("strict_lower_leaves",JSON.stringify(rows.filter(r=>r[0]>=7&&r[3]===9).map(r=>r[0]))===JSON.stringify([8,9]));
  check("selected_equality_leaves",rows.filter(r=>r[3]!==9).every(r=>r[0]===8));
  return {schema:"p196-one-low-two-back-source-check-v1",status:"PASS_SOURCE_PREPARATION_NOT_LEAN_VERIFIED",checks,count:checks.length,scalar_search:false,scope:"Seven already-stated rows substituted only; no assignment census and no completeness credit. Native compile/replay/full6 audit required.",native_processes:0};
}
