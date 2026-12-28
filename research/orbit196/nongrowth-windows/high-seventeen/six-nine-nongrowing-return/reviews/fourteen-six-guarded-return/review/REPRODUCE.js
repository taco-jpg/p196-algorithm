async function reproduceGuard17(readArtifact) {
 const expected = {
  "checker": {
    "bytes": 41412,
    "sha256": "f916791f4a1e6feeec5926c20f918827d2f49ae692a437baae0cc0112b92a361",
    "git_blob": "05d3e6f0bfd6ac01f0270e2994d36df00fd3804b",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 477309,
    "sha256": "9615eaaec4c13d32206a75fe9d8c1ade93374b0b5d3ebe18eca6bfff3ad6369d",
    "git_blob": "71c42841d5b931d16c7728051c595e192bad3bd6",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 116007,
    "sha256": "89300a8e0e59ce3e4d20d0c4e4c6fe5ab10b1b0cef7fc95ff8ab2aedacafe192",
    "git_blob": "c3295123c58d3a92949ed3ccf497228326546bcd",
    "created": true,
    "whole_readback": true
  }
};
 const checker = await readArtifact(expected.checker.git_blob);
 const inputRaw = await readArtifact(expected.input.git_blob);
 const api = new Function(checker + "\nreturn {U,run:reviewG17};")();
 function verify(raw,pin) {
   const p=api.U.pin(raw);
   if(p.git_blob!==pin.git_blob || p.bytes!==pin.bytes || p.sha256!==pin.sha256) throw Error("Artifact identity mismatch");
 }
 verify(checker,expected.checker); verify(inputRaw,expected.input);
 const input=JSON.parse(inputRaw);
 const first=JSON.stringify(api.run(input),null,2)+"\n";
 const second=JSON.stringify(api.run(input),null,2)+"\n";
 if(first!==second) throw Error("Selected reports differ");
 verify(first,expected.report);
 const parsed=JSON.parse(first);
 if(parsed.decision!=="PASS_SOURCE_REVIEW_ONLY_UNCOMPILED") throw Error("Selected source review did not pass");
 return {report:first,checks:parsed.check_count,findings:parsed.finding_count,two_reports_identical:true,native:0,host:0,old_program_replay:0};
}
