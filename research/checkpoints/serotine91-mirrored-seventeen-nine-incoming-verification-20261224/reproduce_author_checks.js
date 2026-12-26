function reproduceMirroredSeventeenController(input,programs) {
 const build=new Function(programs.builder+";return buildMirroredSeventeenController;")();
 const draft=build(input);
 const model=new Function(input.hash_code+"\n"+draft.preparation_model+";return reproduceSeventeenFoundationPreparation;")();
 const prepared=model(draft.files,draft.spec,input.facts.driver,input.facts.control_schema);
 const verify=new Function(programs.validator+";return verifyMirroredSeventeenController;")();
 const report=verify(input,draft,prepared);
 return{draft,prepared,report};
}
