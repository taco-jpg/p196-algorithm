import {readFileSync} from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url);
const {run}=require("./run_returned_runner.cjs");
const result=run(path=>readFileSync(new URL(path,import.meta.url),"utf8"));
console.log(JSON.stringify({status:result.status,current_checks:result.current_checks,input_part_checks:result.input_part_checks,serialization_and_report_checks:result.serialization_and_report_checks,checks_failed:result.checks_failed,reference_count:result.reference_count}));
export default result;
