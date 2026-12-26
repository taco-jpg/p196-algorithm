function reproduceModesAuthorReview(inputText,fullPayload) {
 const B=x=>typeof x==="string"?x:x.content;
 const files=Object.fromEntries(Object.entries(fullPayload).map(([k,v])=>[k,B(v)]));
 const inputs=JSON.parse(inputText);
 const build=new Function(files["build_controls.js"]+";return buildModesController;")();
 const draft=build(inputs);
 const facts=inputs.facts;
 const prep=new Function(files["hash_utilities.js"]+"\n"+files["reproduce_preparation.js"]+";return reproduceModesFoundationPreparation;")()(files,draft.spec,facts.driver,facts.control_schema);
 const base=JSON.parse(inputs.baseline.raw);
 const baseFiles=Object.fromEntries(Object.entries(base.files).map(([k,v])=>[k,B(v)]));
 const baseSpec=JSON.parse(baseFiles["input.json"]);
 const oldPrep=new Function(baseFiles["hash_utilities.js"]+"\n"+baseFiles["reproduce_preparation.js"]+";return reproduceR1FoundationPreparation;")()(baseFiles,baseSpec,base.driver,JSON.parse(inputs.baseline_original_control.raw).schema);
 const report=new Function(files["AUTHOR_CHECKS.js"]+";return verifyModesController;")()(inputs,draft,prep,oldPrep);
 return {draft,prepared:prep,baselinePrepared:oldPrep,report};
}
