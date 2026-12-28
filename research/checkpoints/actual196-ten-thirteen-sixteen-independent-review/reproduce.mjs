import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { createRequire } from "node:module";
const require = createRequire(import.meta.url);
const { H } = require("./hash_runtime.cjs");
const checkSource = require("./check_source.cjs");
const checkReport = require("./check_report.cjs");
const here = path.dirname(fileURLToPath(import.meta.url));
const read = name => fs.readFileSync(path.join(here, name), "utf8");
const inputText = read("INPUTS.json");
const input = JSON.parse(inputText);
const report = JSON.parse(read("COMBINED_REVIEW.json"));
const expected = report.reproduction.current_ordinary_input_pin;
const actual = H(inputText);
if (!["bytes","sha256","git_blob"].every(key => actual[key] === expected[key]))
  throw new Error("Complete current ordinary input pin mismatch");
const sourceResult = checkSource(input, H);
const reportResult = checkReport(report, input, sourceResult, H);
const result = { source_result: sourceResult, report_result: reportResult,
  checks_passed: sourceResult.checks_passed + reportResult.checks_passed,
  checks_failed: sourceResult.checks_failed + reportResult.checks_failed };
console.log(JSON.stringify({ source_commit: report.reviewed_commit,
  source_checks: sourceResult.checks_passed, report_contract_checks: reportResult.checks_passed,
  checks_failed: result.checks_failed, complete_ordinary_references: input.refs.length,
  native_processes:0, parser_invocations:0, original_or_archive_requests:0, opaque_body_reads:0 }, null, 2));
if (result.checks_failed) throw new Error("Current independent review reproduction failed");
export default result;
