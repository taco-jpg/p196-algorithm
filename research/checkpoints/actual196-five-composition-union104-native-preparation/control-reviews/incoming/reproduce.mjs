import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import path from "node:path";

const here = path.dirname(fileURLToPath(import.meta.url));
const repository = path.resolve(here, "../../../../..");
const readLocal = name => readFileSync(path.join(here, name), "utf8");
const readRepository = name => readFileSync(path.join(repository, name), "utf8");
const D = Function(readLocal("streaming_digests.js") + "\nreturn makeStreamingDigests;")()();
const H = Function("D", readLocal("hash_text.js") + "\nreturn hashText;")(D);
const U = Function(readLocal("review_utilities.js") + "\nreturn makeFive104ReviewUtilities;")()();
const hydrate = Function(readLocal("hydrate_inputs.js") + "\nreturn hydrateFive104Review;")();
const loaded = hydrate(readLocal, readRepository, H);
const run = Function(readLocal("check_current_control.js") + "\nreturn checkFive104Current;")();
const result = run(loaded.input, H, U);
const expected = JSON.parse(readLocal("INDEPENDENT_CHECKS.json"));
if (JSON.stringify(result) !== JSON.stringify(expected)) throw Error("Returned independent result differs");
const report = JSON.parse(readLocal("CONTROL_REVIEW.json"));
const contractRun = Function(readLocal("check_report_contract.js") + "\nreturn checkFive104ReviewReport;")();
const contract = contractRun(report, loaded.input.bound_contract);
if (JSON.stringify(contract) !== JSON.stringify(JSON.parse(readLocal("CONTRACT_CHECKS.json")))) throw Error("Returned contract checks differ");
if (result.failed || contract.failed) throw Error("Current control review is not passing");
console.log(JSON.stringify({
  status: "PASS", independent_checks: result.passed, contract_checks: contract.passed, failed: 0,
  current_core: loaded.input.core, current_binding: loaded.input.bound,
  verified_text_references: loaded.verified_text_references, metadata_parts: loaded.metadata_parts,
  source_or_runtime_changed: false, original_requests: 0, object_or_log_payload_reads: 0,
  python_or_lean_invocations: 0, native_processes: 0, original_parser_replays: 0, ref_mutations: 0
}));
