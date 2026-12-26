function reproduceD38R1AuthorReview(inputText,fullPayload) {
 const B=x=>typeof x==="string"?x:x.content;
 const files=Object.fromEntries(Object.entries(fullPayload).map(([k,v])=>[k,B(v)]));
 const inputs=JSON.parse(inputText);
 const build=new Function(files["build_controls.js"]+";return buildController;")();
 const draft=build(inputs);
 const prep=new Function(files["hash_utilities.js"]+"\n"+files["reproduce_preparation.js"]+";return reproduceR1FoundationPreparation;")()(files,draft.spec,draft.facts.driver,draft.facts.control_schema);
 const validationFiles={...files};delete validationFiles["AUTHOR_CHECKS.json"];delete validationFiles["payload_manifest.json"];
 const review=new Function(files["AUTHOR_CHECKS.js"]+";return validateD38R1Controller;")()({...inputs,hash_utilities:files["hash_utilities.js"]},draft.facts,draft,validationFiles,prep);
 return {draft,prepared:prep,review};
}
