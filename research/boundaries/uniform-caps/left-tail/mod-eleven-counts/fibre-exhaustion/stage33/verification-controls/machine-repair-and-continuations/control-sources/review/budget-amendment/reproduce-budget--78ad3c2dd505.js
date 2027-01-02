function reproduceBudgetOnlySuccessor(texts,map,identityOf){
 const need=p=>{const t=texts[p.git_blob];if(typeof t!=="string"||JSON.stringify(identityOf(t))!==JSON.stringify(p))throw Error("Missing exact whole text "+p.git_blob);return t;};
 const fun=p=>eval("("+need(p)+")"), input=Object.fromEntries(Object.entries(map.inputs).map(([k,p])=>[k,{identity:p,text:need(p)}]));
 const exactMetadata=fun(map.metadata_delta_helper),checker=fun(map.checkers.amendment);
 const a=checker(input,identityOf,exactMetadata),n=fun(map.checkers.negatives)(input,checker,identityOf,exactMetadata);
 if(a.failed.length||!n.all_rejected)throw Error("Budget amendment check failed");
 if(JSON.stringify(a)!==JSON.stringify(JSON.parse(need(map.expected_reports.amendment))))throw Error("Amendment report mismatch");
 if(JSON.stringify(n)!==JSON.stringify(JSON.parse(need(map.expected_reports.negatives))))throw Error("Negative report mismatch");
 return {comparisons:a.count,typed_negatives:n.count,all_passed:true,Python_controller_native_actions:0};
}