function reproduceModesR1Controller(input,programs) {
 const draft=new Function(programs.builder+";return buildModesR1Controller;")()(input);
 const prepared=new Function(input.hash_code+"\n"+draft.preparation_model+";return reproduceModesFoundationPreparation;")()(draft.files,draft.spec,input.facts.driver,input.facts.control_schema);
 const report=new Function(programs.validator+";return verifyModesR1Controller;")()(input,draft,prepared);
 return{draft,prepared,report};
}
