"use strict";
function reproduceSixProfilesPreparation(expectedInputs,deriveSource,expectedBinding,codeSource,packageSource,hashSource){
 const U=new Function(expectedInputs.inputs["helpers/evidence_utilities.js"].content+"\nreturn makeEvidenceUtilities;")()();
 const D=new Function(expectedInputs.inputs["helpers/streaming_digests.js"].content+"\nreturn makeStreamingDigests;")()();
 const H=new Function("D",hashSource+"\nreturn hashText;")(D);
 const derivation=new Function(deriveSource+"\nreturn deriveSixProfilesExpected;")()(expectedInputs.inputs,expectedInputs.config,H,U);
 const bundle={derivation,config:expectedInputs.config,expected_binding:expectedBinding,expected_text:JSON.stringify(derivation.expected,null,2)+"\n",code_builder_source:codeSource};
 return new Function(packageSource+"\nreturn buildSixProfilesPackage;")()(bundle,H);
}
