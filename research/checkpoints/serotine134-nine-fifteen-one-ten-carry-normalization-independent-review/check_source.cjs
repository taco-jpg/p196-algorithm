"use strict";
const {checkCore,canonical,declarations,explicitArguments}=require("./check_core.cjs");
const {checkBinding}=require("./check_binding.cjs");
function checkSource(I,H){
 const a=checkCore(I,H),b=checkBinding(I,H),rows=[...a.checks,...b.checks];
 return{schema:"p196-r134-nine-fifteen-carry-current-source-checks-v1",checks_passed:a.checks_passed+b.checks_passed,checks_failed:a.checks_failed+b.checks_failed,core_delta_checks:a.checks_passed,current_binding_checks:b.checks_passed,mathematical_findings:I.findings.length,checks:rows,lean_invocations:0,parser_invocations:0,scalar_enumerations:0,old_suite_replays:0};
}
module.exports={checkSource,canonical,declarations,explicitArguments};
