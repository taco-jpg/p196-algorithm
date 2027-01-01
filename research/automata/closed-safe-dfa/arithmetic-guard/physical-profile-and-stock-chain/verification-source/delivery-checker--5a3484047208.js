function reviewGuard25ObserverDelivery(i,H){
 const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),eq=(name,a,b)=>ok(name,H.equal(a,b)),p=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 for(const [k,v] of Object.entries(i.inputs))eq("Whole final input "+k,H.textPin(v.raw),p(v.pin));
 const A=JSON.parse(i.inputs.author_api.raw),X=JSON.parse(i.inputs.author_index.raw),T=JSON.parse(i.inputs.author_handoff.raw),M=JSON.parse(i.inputs.author_map.raw),B=JSON.parse(i.inputs.author_append.raw),P=JSON.parse(i.inputs.plan.raw);
 for(const [k,key]of [["source","source"],["expected_plan","plan"],["whole_inverse","inverse"],["input_schema","schema"]])for(const [n,z]of [["API",A],["INDEX",X],["HANDOFF",T]])eq(n+" "+k,p(z[k]),p(i.inputs[key].pin));
 for(const[n,z]of [["INDEX",X],["HANDOFF",T]])eq(n+" API",p(z.api),p(i.inputs.author_api.pin));
 eq("HANDOFF INDEX",p(T.index),p(i.inputs.author_index.pin));eq("HANDOFF MAP",p(T.map),p(i.inputs.author_map.pin));
 for(const[n,z]of [["API",A],["INDEX",X],["HANDOFF",T]])eq(n+" frozen",z.frozen,P.frozen);eq("API complete scope counts",A.counts,P.counts);eq("INDEX validation counts",X.counts,{static_comparisons:90,static_findings:0,focused_cases:6,focused_failures:0,closed_parent_cases_reused:27});eq("HANDOFF delivery counts",T.counts,{base_paths:16,append_paths:2,total_paths:18,static_comparisons:90,static_findings:0,focused_cases:6,focused_failures:0,reused_parent_cases:27});
 eq("API manifest",p(A.manifest),p(P.manifest));eq("API selection",p(A.selection),p(P.selection));eq("API interface",p(A.interface),p(P.interface));
 eq("API synthetic counts",[A.validation.focused_cases,A.validation.focused_passed,A.validation.focused_failed],[6,6,0]);ok("Parent27 suite reused without rerun",A.validation.reused_parent_cases===27&&A.validation.broader_parent_suite_rerun===false);
 eq("API test result pin",p(A.reproducibility.focused_results),p(i.inputs.author_tests.pin));eq("API schema export",A.exported_function,"observeOriginalGuard25(planRaw, input, readMember)");
 eq("Append base",p(B.base_map),p(i.inputs.author_map.pin));const rows=[...M.files,...B.files];ok("Exactly18 safe unique paths",rows.length===18&&new Set(rows.map(x=>x.path)).size===18&&rows.every(x=>!x.path.startsWith("/")&&!x.path.split("/").includes("..")));
 for(const [j,r]of i.readback.entries()){ok("Readback success "+j,r.status==="fulfilled");if(r.status==="fulfilled"){eq("Readback identity "+j,r.value.pin,r.value.expected);eq("Readback placement "+j,r.value.path,rows[j].path);}}
 ok("No actual evidence in author",A.actual_evidence_used===false);ok("Core static zero findings",i.core.findings.length===0);ok("Independent synthetic six pass",i.synthetic.failed===0&&i.synthetic.passed===6&&i.synthetic.equals_author_results===true);
 return{schema:"P196_GUARD25_OBSERVER_DISTINCT_DELIVERY_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks,actual_evidence_used:false,native_or_endpoint_actions:0};
}
