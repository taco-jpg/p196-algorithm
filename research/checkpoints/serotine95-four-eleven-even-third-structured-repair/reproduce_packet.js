function reproducePacket(readText) {
  const D=new Function(readText("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
  const H=new Function("D",readText("hash_text.js")+"\nreturn hashText;")(D);
  const L=new Function(readText("source_review_helpers.js")+"\nreturn makeSourceReviewHelpers;")()();
  const m=JSON.parse(readText("AUTHOR_INPUTS_MANIFEST.json"));
  const exact=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pieces=m.parts.map(p=>{const t=readText(p.path);if(!exact(H(t),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}))throw Error("Input part pin mismatch: "+p.path);return t;});
  const whole=pieces.join("");
  if(!exact(H(whole),m.whole))throw Error("Whole input pin mismatch");
  const I=JSON.parse(whole);
  const report=new Function(readText("check_source_repair.js")+"\nreturn checkRepair;")()(I,H,L);
  const expected=JSON.parse(readText("AUTHOR_CHECKS.json"));
  if(!exact(report,expected)||report.checks_failed)throw Error("Author report reproduction mismatch");
  if(readText("sources/FourElevenEvenThirdIncomingProfile.lean.txt")!==I.candidate.content)throw Error("Candidate source mismatch");
  if(readText("sources/ImportedAudit.lean.txt")!==I.records.audit.content)throw Error("Candidate audit mismatch");
  return {schema:"p196-four-even-returned-text-reproduction-v1",checks_passed:report.checks_passed,checks_failed:report.checks_failed,input:m.whole,parts:m.parts.length,source:H(I.candidate.content),audit:H(I.records.audit.content),serialized_report_exact:true,proof_execution:false};
}