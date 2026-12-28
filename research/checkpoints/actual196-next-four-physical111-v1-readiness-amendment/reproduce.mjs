export function reproduce(files){
 const moduleOf=s=>{const m={exports:{}};new Function("module",s)(m);return m.exports;};
 const H=moduleOf(files["hash_runtime.cjs"]).H,I=JSON.parse(files["INPUTS.json"]),R=JSON.parse(files["CONTROL_REVIEW.json"]);
 const current=moduleOf(files["check_current.cjs"]).run(I,H),contract=moduleOf(files["check_report.cjs"]).run(R,I);
 const comparisons=[
 {name:"whole returned focused check result",pass:JSON.stringify(current)===JSON.stringify(JSON.parse(files["CURRENT_CHECKS.json"]))},
 {name:"whole returned current report contract",pass:JSON.stringify(contract)===JSON.stringify(JSON.parse(files["REPORT_CHECKS.json"]))}
 ];
 const checks=[...current.checks,...contract.checks,...comparisons];
 return {schema:"p196-physical111-returned-readiness-reproduction-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,current:{passed:current.passed,failed:current.failed},report_contract:{passed:contract.passed,failed:contract.failed},comparison_checks:2,checks,original_reads:0,parser_invocations:0,native_executions:0,opaque_body_reads:0};
}
// CLI_ONLY
if(process.argv[1]&&import.meta.url===new URL("file://"+process.argv[1]).href){
 const fs=await import("node:fs/promises"),path=await import("node:path"),root=path.dirname(process.argv[1]);
 const names=["hash_runtime.cjs","INPUTS.json","CONTROL_REVIEW.json","check_current.cjs","check_report.cjs","CURRENT_CHECKS.json","REPORT_CHECKS.json"];
 const files=Object.fromEntries(await Promise.all(names.map(async n=>[n,await fs.readFile(path.join(root,n),"utf8")])));
 const result=reproduce(files);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
}
