export function reproduce(files){
 const moduleOf=s=>{const m={exports:{}};new Function("module",s)(m);return m.exports;};
 const H=moduleOf(files["hash_runtime.cjs"]).H,I=JSON.parse(files["INPUTS.json"]),R=JSON.parse(files["PARSER_SOURCE_REVIEW.json"]);
 const current=moduleOf(files["check_current.cjs"]).checkCurrent(I,H);
 const contract=moduleOf(files["check_report.cjs"]).run(R,I,H);
 const comparisons=[
  {name:"returned current source checks equal saved result",pass:JSON.stringify(current)===JSON.stringify(JSON.parse(files["CURRENT_CHECKS.json"]))},
  {name:"returned report contract equals saved result",pass:JSON.stringify(contract)===JSON.stringify(JSON.parse(files["REPORT_CHECKS.json"]))}
 ];
 const checks=[...current.checks,...contract.checks,...comparisons];
 return {schema:"p196-independent-parser-source-returned-reproduction-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,current:{passed:current.passed,failed:current.failed},report_contract:{passed:contract.passed,failed:contract.failed},comparison_checks:comparisons.length,actual_parser_invocations:0,synthetic_parser_invocations:0,original_reads:0,native_executions:0,checks};
}
// CLI_ONLY
if(process.argv[1]&&import.meta.url===new URL("file://"+process.argv[1]).href){
 const fs=await import("node:fs/promises"),path=await import("node:path");
 const root=path.dirname(process.argv[1]),names=["hash_runtime.cjs","INPUTS.json","PARSER_SOURCE_REVIEW.json","check_current.cjs","check_report.cjs","CURRENT_CHECKS.json","REPORT_CHECKS.json"];
 const files=Object.fromEntries(await Promise.all(names.map(async p=>[p,await fs.readFile(path.join(root,p),"utf8")])));
 const result=reproduce(files);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
}
