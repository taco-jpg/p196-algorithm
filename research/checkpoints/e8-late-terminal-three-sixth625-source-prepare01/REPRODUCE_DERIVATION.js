(function ReproduceLateTerminalPreparation01(index, texts){
 const get=k=>texts[index.inputs[k].git_blob];
 const H=eval(get("hash_utility")),G=H,T=eval(get("derivation_helpers")),F=eval("("+get("function_parser")+")");
 for(const [k,p] of Object.entries(index.inputs)){const s=texts[p.git_blob];if(typeof s!=="string"||JSON.stringify(H.textPin(s))!==JSON.stringify(p))throw Error("input "+k);}
 const driver=get("baseline_driver"),globals={};
 const names=[...driver.slice(0,driver.indexOf("\ndef need(")).matchAll(/^([A-Z][A-Z0-9_]*) = /gm)].map(m=>m[1]);
 for(const name of names){const region=T.assignment(driver,name);if(name==="PLAN_KEYS")continue;globals[name]=JSON.parse(region.text.replace(/"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\b(?:True|False|None)\b/g,m=>m[0]==='"'||m[0]==="'"?m:({True:"true",False:"false",None:"null"})[m]));}
 const B={globals,driver,workflow:get("baseline_workflow"),outer:JSON.parse(get("baseline_outer")),functions:F(driver,H.textPin(driver)),proof_plan:JSON.parse(get("baseline_proof_plan")),static:JSON.parse(get("baseline_static")),descriptor:JSON.parse(get("baseline_descriptor")),input_bindings:JSON.parse(get("baseline_input_bindings")),runtime:JSON.parse(get("baseline_runtime"))};
 const S=Object.fromEntries(Object.keys(index.inputs).filter(x=>x.startsWith("source:")).map(x=>[x.slice(7),get(x)])),N=JSON.parse(get("config")).names;
 const M=eval(get("source_metadata_generator"))(B,N,S,H,T),C=eval(get("control_generator"))(B,N,M,get("validation"),H,T);
 for(const [k,p] of Object.entries(index.output_pins)){const actual=M.pins[k]||C.pins[k];if(JSON.stringify(actual)!==JSON.stringify(p))throw Error("output "+k);}
 return{metadata:M,controls:C};
})