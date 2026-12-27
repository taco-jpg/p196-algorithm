"use strict";
// Executes only the independent DATA checker over immutable text inputs.
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const [baseDir, repairDir, output] = process.argv.slice(2);
if (!baseDir || !repairDir || !output) {
  throw new Error("Usage: node REPRODUCE_REVIEW.cjs BASE_PACKET CORRECTION_PACKET OUTPUT_JSON");
}
const here = __dirname;
const read = p => fs.readFileSync(p, "utf8");
const data = JSON.parse(read(path.join(here, "INDEPENDENT_DATA_METADATA.json")));
function completeBodies(directory, rows) {
  const root = path.resolve(directory);
  const result = {};
  for (const row of rows) {
    const target = path.resolve(root, row.path);
    if (!target.startsWith(root + path.sep)) throw new Error("Nonrelative input path");
    if (fs.lstatSync(target).isSymbolicLink()) throw new Error("Symlink input");
    result[row.path] = read(target);
  }
  return result;
}
data.base.files = completeBodies(baseDir, data.base.rows);
data.repair.files = completeBodies(repairDir, data.repair.rows);
const H = vm.runInNewContext(
  read(path.join(here, "HASH_HELPERS.js")) + "\n;({pins,canon,treeFromFiles,utf8});", {});
const review = vm.runInNewContext(
  read(path.join(here, "INDEPENDENT_DATA_CHECKER.js")) + "\n;reviewZeroExclusionChain;", {});
const result = review(data, H);
const text = JSON.stringify(result, null, 2) + "\n";
const expected = read(path.join(here, "INDEPENDENT_DATA_CHECKS.json"));
fs.writeFileSync(output, text, {flag:"wx"});
if (text !== expected) throw new Error("Complete independent report mismatch");
if (result.failed !== 0 || result.check_count !== 2311) throw new Error("Review predicate failure");
process.stdout.write(JSON.stringify({
  status:"PASS", check_count:result.check_count, failed:result.failed,
  whole_report_equal:true, report:H.pins(text),
  base_whole_bodies:data.base.rows.length,
  current_whole_bodies:data.repair.rows.length,
  Lean:0, model:0, controller:0, project_helper:0, network:0
}) + "\n");
