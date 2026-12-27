function prepareRecoveredReview(read,H){
const m=JSON.parse(read("recovery/RECOVERY_INPUT_MANIFEST.json"));if(m.part_count!==m.parts.length)throw Error("Part count");const pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const text=m.parts.map(p=>{const s=read("recovery/"+p.path);if(!pin(H(s),p))throw Error("Part pin "+p.path);return s;}).join("");if(!pin(H(text),m.whole))throw Error("Complete input pin");
return {Q:JSON.parse(text),X:JSON.parse(read("ACTUAL_INPUT_METADATA.json")),manifest:m};
}
function reproduceRecoveredReview(read,prepared){
const get=(f,n)=>new Function(read(f)+"\nreturn "+n+";")(),H=get("make_hash.js","makeHash")(read("streaming_digests.js"),read("hash_text.js")),W=prepared||prepareRecoveredReview(read,H),Q=W.Q,X=W.X,F=Q.core_files,stable=x=>Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x,equal=(a,b)=>JSON.stringify(stable(a))===JSON.stringify(stable(b)),check=(a,b,n)=>{if(!equal(a,b))throw Error(n);};
const am=JSON.parse(F["preparation/FIVE_EVEN_UPPER_CLOCK_INPUTS_MANIFEST.json"]),A=JSON.parse(am.parts.map(x=>F[x.path]).join("")),rows=A.selected.map((x,i)=>({role:x.role,source:x.source.content,audit:x.audit.content,report:JSON.parse(x.peer.content),report_text:x.peer.content,report_pin:x.peer.pin,expected_imports:i===2?["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]:["P196.Foundations.LychrelDigitSums"],expected_source_commit:x.pair}));
const sourceCheck=get("check_source_contracts.js","checkPreparedSourceContracts"),source=sourceCheck(rows,H);check(source,JSON.parse(read("SOURCE_API_CHECKS.json")),"Source/API result");
const loc=Object.fromEntries(A.selected.map(x=>[x.role,{commit:x.peer.commit,path:x.peer.path}])),E=get("reconstruct_selection.js","expectedSourceSelection")(rows,source.extracted,loc,JSON.parse(F["five-even-upper-clock-baseline/PROJECT_CLOSURE.json"]),A.identity.gate_prefix,H);
check(E,JSON.parse(read("EXPECTED_SELECTION.json")),"Independent selected types/project");
const author=new Function(F["preparation/reproduce_five_even_upper_clock.js"]+"\nreturn reproduceEvenUpperClock;")()(p=>F[p]);check(author,JSON.parse(read("AUTHOR_REPRODUCTION.json")),"Author serialized reproduction");
const I=get("build_inputs.js","buildRecoveredInputs")(Q,rows,E,author),PR=get("python_regions.js","pythonRegions");
const core=get("check_core.js","reviewRecoveredFiveCore")(I,H,PR,sourceCheck),final=get("check_final.js","checkRecoveredFinal")(Q,X,H,PR);check(core,JSON.parse(read("CORE_CHECKS.json")),"Recovered core result");check(final,JSON.parse(read("FINAL_CHECKS.json")),"Recovered final result");
const checks=[...core.checks.map(x=>({...x,id:"core: "+x.id})),...final.checks.map(x=>({...x,id:"final: "+x.id}))],V=JSON.parse(read("INDEPENDENT_RESULTS.json"));check(checks,V.checks,"439 independent checks");
const contract=get("check_report_contract.js","checkRecoveredReport")(JSON.parse(read("COMBINED_REVIEW.json")),Q,V,H);check(contract,JSON.parse(read("REPORT_CONTRACT_CHECKS.json")),"26 native-report contract checks");
if(V.checks_failed||contract.checks_failed)throw Error("Failed review");
return {schema:"p196-r126-recovered-five-serialized-reproduction-v1",status:"PASS",current_checks:V.checks_passed,current_failures:0,report_contract_checks:contract.checks_passed,source_contract_checks_included_in_core:source.checks_passed,author_checks_separate:author.actual_static_checks_passed,recovery_input:W.manifest.whole,all_results_exact:true,production_and_proof_operations:0};
}
