"use strict";
const fs = require("fs");
const cp = require("child_process");
const crypto = require("crypto");
const { generateSources } = require("../actual196_native22_trace_41ada/source_generator.js");
if (process.argv.length !== 3 || process.argv[2] !== "--check") throw Error("Use --check; source files are never overwritten.");
const manifest = JSON.parse(fs.readFileSync("reports/research/Actual196Native22Refutation/source_manifest.json", "utf8"));
const digest = raw => crypto.createHash("sha256").update(raw).digest("hex");
cp.execFileSync("git", ["fetch", "origin", manifest.input_commit], {stdio:"inherit"});
const input = {};
for (const pin of manifest.inputs) {
  const path = manifest.input_prefix + pin.path;
  const raw = cp.execFileSync("git", ["show", manifest.input_commit + ":" + path], {maxBuffer:32*1024*1024});
  if (raw.length !== pin.bytes || digest(raw) !== pin.sha256) throw Error("Input byte/hash mismatch: " + path);
  input[pin.path] = raw.toString("utf8");
}
const coreLines = input["rebased_core.cnf"].trim().split("\n");
if (coreLines.shift() !== "p cnf 12063 19462") throw Error("Wrong exact core header");
const numbers = text => text.trim().split(/\s+/).map(token => {
  if (!/^-?\d+$/.test(token)) throw Error("Invalid integer token");
  const value = Number(token);
  if (!Number.isSafeInteger(value)) throw Error("Unsafe integer");
  return value;
});
const core = coreLines.map(line => {
  const a = numbers(line);
  if (a.pop() !== 0 || a.some(x => x === 0 || Math.abs(x) > 12063)) throw Error("Malformed core clause");
  return a;
});
const savedRows = JSON.parse(input["core_clauses.json"]);
if (savedRows.query_sha256 !== manifest.query_sha256) throw Error("Original query pin mismatch");
const rows = savedRows.clauses;
const mapping = JSON.parse(input["compaction_map.json"]);
if (core.length !== 19462 || rows.length !== core.length || mapping.compact_variable_to_original_DIMACS.length !== 12063) throw Error("Wrong core shape");
for (let i=0;i<core.length;i++) {
  const row=rows[i], c=core[i];
  if (row.compact_id!==i+1 || row.original_id!==mapping.initial_clause_ids[i] ||
      JSON.stringify(c)!==JSON.stringify(row.compact_literals) ||
      JSON.stringify(c.map(x=>Math.sign(x)*mapping.compact_variable_to_original_DIMACS[Math.abs(x)-1]))!==JSON.stringify(row.literals))
    throw Error("Clause or variable inverse mismatch at " + i);
}
let last = core.length, additions = 0, deletions = 0, hints = 0, empties = 0;
const actions = input["rebased_core.lrat"].trim().split("\n").map(line => {
  const tokens=line.trim().split(/\s+/);
  if (tokens[1]==="d") {
    const ids=numbers(tokens.slice(2).join(" "));
    if (ids.pop()!==0 || ids.some(id=>id<=0 || id>last)) throw Error("Malformed deletion");
    deletions++;
    return {kind:"del",ids};
  }
  const a=numbers(line), id=a.shift(), zero=a.indexOf(0);
  if (id!==++last || zero<0 || a[a.length-1]!==0) throw Error("Non-dense addition");
  const clause=a.slice(0,zero), rupHints=a.slice(zero+1,-1);
  if (clause.some(x=>x===0 || Math.abs(x)>12063) || rupHints.some(x=>x<=0 || x>=id)) throw Error("Invalid clause or non-RUP hint");
  additions++; hints+=rupHints.length;
  if (clause.length===0) empties++;
  return {kind:clause.length?"addRup":"addEmpty",id,clause,hints:rupHints};
});
if (actions.length!==22118 || additions!==11649 || deletions!==10469 || hints!==384951 || empties!==1 || actions.at(-1).kind!=="addEmpty") throw Error("Wrong exact action census");
const generated = generateSources(core,rows,actions,mapping);
const originalChecked = generated["Checked.lean"];
if (digest(Buffer.from(originalChecked,"utf8")) !== "89d7540b59b373420ac5c131f67511d63f1e5d5ebdd31940234e8ec7e73e7d85") throw Error("Original Checked source identity changed");
const proofBefore = "theorem core_relabel_exact :\n    compactCore.relabel originalVariable = selectedCore := by\n  decide +kernel";
const proofAfter = "#check Std.Tactic.BVDecide.LRAT.check_sound\n\ntheorem core_relabel_exact :\n    compactCore.relabel originalVariable = selectedCore := by\n  rfl\n\n#check core_relabel_exact";
if (originalChecked.split(proofBefore).length !== 2) throw Error("Relabel proof replacement is not unique");
let repairedChecked = originalChecked.replace(proofBefore,proofAfter);
const finalMarker = "theorem compactCore_unsat : compactCore.Unsat :=";
if (repairedChecked.split(finalMarker).length !== 2) throw Error("Diagnostic marker is not unique");
repairedChecked = repairedChecked.replace(finalMarker,"#check compactCore_checked\n\n"+finalMarker);
generated["Checked.lean"] = repairedChecked;
for (const row of manifest.modules) {
  const name=row.path.split("/").at(-1), actual=fs.readFileSync(row.path), expected=Buffer.from(generated[name],"utf8");
  if (!actual.equals(expected) || expected.length!==row.bytes || digest(expected)!==row.source_sha256) throw Error("Generated source mismatch: "+row.path);
}
console.log(JSON.stringify({status:"PASS_EXACT_LITERAL_REPRODUCTION",query_sha256:manifest.query_sha256,core_clauses:core.length,actions:actions.length,modules:manifest.modules.length,solver_calls:0,proof_checker_calls:0}));
