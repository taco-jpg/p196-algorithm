async function reproduceSixNine19(readArtifact) {
 const expected={
  "checker": {
    "bytes": 39205,
    "sha256": "193968bc88f4144636216c77e6adce399afc87b04f590791d67080e3c9c02c03",
    "git_blob": "4cc9b519630db49144d0699a8fef902bdbddba32",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 831382,
    "sha256": "22d2fd78ace7797387df6f429b031c4a2f9522a40a9412f9c9bffc716e3b643b",
    "git_blob": "55ec400dc6d412a501349099438181e34caa3243",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 326917,
    "sha256": "d23dab09efeed47ee9b0e87426b826ebe71ad208f227407e245d964065cd38cd",
    "git_blob": "219829e9dcafdaf577d47171ee0625c8f8bcfc71",
    "created": true,
    "whole_readback": true
  }
};
 const checker=await readArtifact(expected.checker.git_blob);
 const inputRaw=await readArtifact(expected.input.git_blob);
 const api=new Function(checker+"\nreturn {U,run:reviewSixNine19};")();
 function verify(raw,pin){const p=api.U.pin(raw);if(p.git_blob!==pin.git_blob||p.bytes!==pin.bytes||p.sha256!==pin.sha256)throw Error("Artifact identity mismatch");}
 verify(checker,expected.checker);verify(inputRaw,expected.input);
 const input=JSON.parse(inputRaw),first=JSON.stringify(api.run(input),null,2)+"\n",second=JSON.stringify(api.run(input),null,2)+"\n";
 if(first!==second)throw Error("Selected reports differ");verify(first,expected.report);
 const r=JSON.parse(first);if(r.decision!=="PASS_SOURCE_REVIEW_ONLY_UNCOMPILED")throw Error("Source review did not pass");
 return {report:first,checks:r.checks,findings:r.findings,two_reports_identical:true,native:0,host:0,old_program_replay:0};
}
