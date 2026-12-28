async function reproduce(fetchRaw) {
 const expected={
  "checker": {
    "bytes": 33994,
    "sha256": "ec4684beda830d3a77bbe9bfd6650425883ceed463e16006e1fbfc979d71ac26",
    "git_blob": "6d03a0f0c425004c29a59e5dd6a10569f725b4c5",
    "created": true,
    "whole_readback": true
  },
  "input": {
    "bytes": 448825,
    "sha256": "0c728689ce5c471a77cd5007ce7aabf9adf7fb29678b961084839501ee2a060c",
    "git_blob": "be059cf75a03559270d7ec02b51178cc500a15db",
    "created": true,
    "whole_readback": true
  },
  "report": {
    "bytes": 274120,
    "sha256": "c6be6d41151c477a208b3cb2a22077f8cca9cc5dc7dd54d9f0ef4eba96035c79",
    "git_blob": "ecff3547f484e184f248e01d771e71d86b032806",
    "created": true,
    "whole_readback": true
  }
};
 const checker=await fetchRaw(expected.checker.git_blob);
 const api=new Function(checker+"\nreturn {U,reviewE3};")();
 function exact(raw,pin,label){const p=api.U.pin(raw);for(const k of ["git_blob","bytes","sha256"])if(p[k]!==pin[k])throw Error(label+" identity "+k);}
 exact(checker,expected.checker,"checker");
 const input=await fetchRaw(expected.input.git_blob),saved=await fetchRaw(expected.report.git_blob);
 exact(input,expected.input,"complete input");exact(saved,expected.report,"report");
 const first=JSON.stringify(api.reviewE3(JSON.parse(input)),null,2)+"\n";
 const second=JSON.stringify(api.reviewE3(JSON.parse(input)),null,2)+"\n";
 if(first!==second||first!==saved)throw Error("Complete independent outputs differ");
 const report=JSON.parse(first);if(report.status!=="PASS_SOURCE_ONLY_UNCOMPILED")throw Error("Unexpected result");
 return{status:report.status,checks:report.checks,findings:report.findings,typed_arguments:report.typed_arguments,report:api.U.pin(first),whole_reports_equal:true,native:0,old_suite_replay:0};
}
