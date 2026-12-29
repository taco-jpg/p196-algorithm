function verify227PostFinalizationContinuation(files,baseline,scope,H) {
 const checks=[],small=x=>{const s=JSON.stringify(x);return s&&s.length>1200?{whole_value:H.fingerprint(s)}:x;};
 function ck(label,a,b){const pass=JSON.stringify(a)===JSON.stringify(b);checks.push({label,pass,actual:small(a),expected:small(b)});if(!pass)throw Object.assign(Error(label),{checks});}
 const obj=p=>JSON.parse(files[p]),runner=files["HOSTED_RUNNER.py"],workflow=files["HOSTED_WORKFLOW.yml.txt"],input=obj("INPUT_BINDINGS.json");
 ck("helper remains after finalize",runner.indexOf("run.finalize()")>=0&&runner.lastIndexOf("emit_public_admitted_evidence(")>runner.indexOf("run.finalize()"),true);
 ck("unchanged final cleanup and upload route",workflow.includes("if: always()")&&workflow.includes("if-no-files-found: error")&&workflow.includes("retention-days: 90"),true);
 ck("scope root current",runner.includes('PACKET = "'+scope.root+'"')&&workflow.includes(scope.root+"/ACTIVATION.json"),true);
 ck("dedicated workflow self-binding",workflow.includes(scope.workflow_path),true);
 ck("no operative activation file",Object.keys(files).some(p=>p==="ACTIVATION.json"||p.startsWith(".github/")),false);
 ck("no controller/helper/native execution",Object.values(input.execution).every(x=>x===0),true);
 ck("full old history events retained",obj("PRESERVED_HISTORY.json").events.slice(0,JSON.parse(baseline["PRESERVED_HISTORY.json"]).events.length),JSON.parse(baseline["PRESERVED_HISTORY.json"]).events);
 ck("current history excludes exact-total reset",obj("PRESERVED_HISTORY.json").latest_observation.exact_total_seconds,null);
 ck("opaque receipt not reserialized",obj("PRESERVED_HISTORY.json").raw_native_receipts_reserialized,false);
 return {schema:"p196-native227-current-author-control-comparisons-v1",status:"ALL_CURRENT_CONTROL_DATA_COMPARISONS_PASS",checks,count:checks.length,failed:checks.filter(x=>!x.pass),native:0,provider_compile_replay:0,source_proof_suite:0,old_control_suite:0};
}