function runAuthorComparison(inputText,checkerText){
  const input=JSON.parse(inputText);
  const {H,U}=new Function(input.utility.raw+";return {H,U};")();
  if(JSON.stringify(input.utility.pin)!==JSON.stringify(H.textPin(input.utility.raw)))
    throw Error("utility pin mismatch");
  const start=Date.now();
  const report=new Function("input","H","U",checkerText)(input,H,U);
  return {report,execution:{
    schema:"p196-agent387-actual-Q-author-execution-v1",role:"AUTHOR",operator:387,
    claim:input.claim,checker:H.textPin(checkerText),input:H.textPin(inputText),
    input_custody:"Ordered whole-read parts; assembled whole is computed-only",
    started_at_unix_ms:start,finished_at_unix_ms:Date.now(),
    status:report.status,checks:report.checks,
    author_comparison_invocations:1,native_executions:0,inverse_executions:0,
    rank_propagations:0,source_changes:0,audit_changes:0
  }};
}
