"use strict";
function reproduceSixProfilesExpected(bundle,deriveSource,hashSource){
 const U=new Function(bundle.inputs["helpers/evidence_utilities.js"].content+"\nreturn makeEvidenceUtilities;")()();
 const D=new Function(bundle.inputs["helpers/streaming_digests.js"].content+"\nreturn makeStreamingDigests;")()();
 const H=new Function("D",hashSource+"\nreturn hashText;")(D);
 return new Function(deriveSource+"\nreturn deriveSixProfilesExpected;")()(bundle.inputs,bundle.config,H,U);
}
