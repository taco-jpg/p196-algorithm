function runIndependent(inputText, checkerText) {
 const input=JSON.parse(inputText);
 const {H,U}=new Function(input.utility.raw+";return {H,U};")();
 const expected=input.utility.pin,actual=H.textPin(input.utility.raw);
 if(JSON.stringify(expected)!==JSON.stringify(actual))throw Error("utility pin mismatch");
 const start=Date.now(),report=new Function("input","H","U",checkerText)(input,H,U);
 return {report,execution:{schema:"p196-agent387-selected-review-execution-v1",operator:387,claim:input.claim,checker:H.textPin(checkerText),input:H.textPin(inputText),input_custody:"Complete ordered parts; assembled whole is computed-only",started_at_unix_ms:start,finished_at_unix_ms:Date.now(),status:report.status,checks:report.checks,native_executions:0,inverse_executions:0,rank_propagations:0,source_changes:0,audit_changes:0}};
}