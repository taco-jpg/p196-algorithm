import {readFileSync} from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {run}=require("./run_returned_runner.cjs");
const result=run(path=>readFileSync(new URL(path,import.meta.url),"utf8"));
console.log(JSON.stringify({status:result.status,source_checks:result.source_checks,report_checks:result.report_checks,total_checks:result.total_checks,checks_failed:result.checks_failed,reference_count:result.reference_count}));
export default result;
