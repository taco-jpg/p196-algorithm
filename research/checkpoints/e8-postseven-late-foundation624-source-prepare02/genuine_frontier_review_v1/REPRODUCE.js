function reproducePostLate02(T,F,V,TreeV,G,H){
 const controls=V(T,F,G,H),candidate=TreeV(F.candidate,G),author=TreeV(F.author,G);
 const parts=[["controls",controls],["fresh_candidate",candidate],["fresh_author_publication",author]];
 const checks=parts.flatMap(([component,r])=>r.checks.map(c=>({component,...c})));
 return{schema:"p196.e8.postlate-prepare02.genuine-combined-checks.v1",status:checks.every(c=>c.result==="PASS")?"PASS_WITH_DESCRIPTIVE_ERRATUM":"FAIL",check_count:checks.length,counts:Object.fromEntries(parts.map(([k,r])=>[k,r.check_count])),checks,failures:checks.filter(c=>c.result!=="PASS"),source_changes:0,compiler_calls:0,original_calls:0,ref_actions:0};
}
