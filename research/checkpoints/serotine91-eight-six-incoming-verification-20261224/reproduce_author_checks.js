function reproduceA6AuthorChecks(payload,inputs) {
 const files={...payload};
 for(const p of ["AUTHOR_CHECKS.json","REPRODUCTION.json","payload_manifest.json"])delete files[p];
 const facts=JSON.parse(files["BUILD_FACTS.json"]);
 const builder=new Function(files["build_controller.js"]+"\nreturn buildA6Controller;")();
 const at=files["build_controller.js"].indexOf("function buildA6Controller(");
 if(at<0)throw Error("Builder declaration absent");
 const hashPrefix=files["build_controller.js"].slice(0,at);
 const model=new Function(hashPrefix+files["reproduce_preparation.js"]+"\nreturn reproduceEightSixPreparation;")();
 const validator=new Function(files["AUTHOR_CHECKS.js"]+"\nreturn validateA6Controller;")();
 const draft=builder(inputs,facts,files["SOURCE_REVIEW_VALIDATION_BLOCK.py.txt"]);
 for(const [p,raw]of Object.entries(draft.files))if(files[p]!==raw)throw Error("Current derived file differs: "+p);
 const prepared=model(files,JSON.parse(files["input.json"]));
 if(prepared.raw!==files["EXPECTED_PREPARED_CONTROL.json"])throw Error("Prepared control differs");
 const report=validator(inputs,facts,draft,files,prepared);
 if(JSON.stringify(report,null,2)+"\n"!==payload["AUTHOR_CHECKS.json"])throw Error("Author report differs");
 return report;
}
