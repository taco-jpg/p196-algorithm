/* Inert source. Exactly one fresh constructor call is below.
 * Root-controlled Python supervision owns authorization, hard timeout and custody.
 * No exporter, Lean, old frontier, auxiliary search, or child process is invoked.
 */
import fs from "node:fs";
import path from "node:path";
import { createHash } from "node:crypto";
import { constructFreshOriginal196 } from "./original196_sparse_sink_constructor.mjs";

const MiB = 1024 * 1024;
const OUTPUT = "/home/runner/work/_temp/p196-original196-sparse-sink-construction-0001-output";
const PACKAGE = "/home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/hosted_construction_0001";
const LIMITS = Object.freeze({
  maxActions:500000,maxProductRows:150000,maxSafetyRows:150000,
  maxImplications:500000,maxForcedSlots:20000,maxForbiddenSlots:500000,maxWallMilliseconds:120000
});
const requireValue = (value, message) => { if (!value) throw new Error(message); };
function pin(raw) {
  const bytes = Buffer.isBuffer(raw) ? raw : Buffer.from(raw, "utf8");
  return {bytes:bytes.length,
    sha256:createHash("sha256").update(bytes).digest("hex"),
    git_blob:createHash("sha1").update(Buffer.from("blob " + bytes.length + "\0")).update(bytes).digest("hex")};
}
function exact(a,b) {
  return a.bytes===b.bytes && a.sha256===b.sha256 && a.git_blob===b.git_blob;
}
function input(name, expected) {
  requireValue(/^[a-zA-Z0-9_]+\.json$/.test(name), "fixed input basename");
  const filename = path.join(PACKAGE, "inputs", name);
  const fd = fs.openSync(filename, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW);
  try {
    const before = fs.fstatSync(fd);
    requireValue(before.isFile() && before.size <= 2 * MiB, "bounded regular input");
    const raw = fs.readFileSync(fd);
    const after = fs.fstatSync(fd);
    requireValue(before.size===after.size && before.mtimeMs===after.mtimeMs &&
      before.ctimeMs===after.ctimeMs && raw.length===before.size && exact(pin(raw),expected),
      "whole immutable input identity");
    const text = raw.toString("utf8");
    requireValue(Buffer.from(text,"utf8").equals(raw), "exact input UTF8");
    return text;
  } finally { fs.closeSync(fd); }
}
function writeOnce(name, value, cap) {
  requireValue(/^[A-Za-z0-9_.-]+$/.test(name), "owned output basename");
  const raw = Buffer.isBuffer(value) ? value : Buffer.from(value,"utf8");
  requireValue(raw.length<=cap, "OUTPUT_FILE_BOUND_EXCEEDED:" + name + ":" + raw.length);
  fs.writeFileSync(path.join(OUTPUT,name), raw, {flag:"wx", mode:0o600});
  return pin(raw);
}
let entered = false;
try {
  requireValue(process.argv.length===4 && process.argv[2]===path.join(PACKAGE,"construction_plan.json") &&
    process.argv[3]===OUTPUT, "exact driver arguments");
  const planRaw=fs.readFileSync(process.argv[2]);
  requireValue(planRaw.length<=MiB, "plan bound");
  const plan=JSON.parse(planRaw.toString("utf8"));
  requireValue(plan.schema==="p196.original196.sparse_sink_constructor.hosted_plan.v1" &&
    plan.scope==="original196-sparse-sink-construction-0001" &&
    JSON.stringify(plan.constructor_limits)===JSON.stringify(LIMITS),
    "fixed construction limits");
  requireValue(Array.isArray(plan.inputs) && plan.inputs.length===7, "seven exact inputs");
  const rawInputs=Object.create(null), names=new Set();
  let inputBytes=0;
  for(const d of plan.inputs) {
    requireValue(typeof d.key==="string" && !names.has(d.key) &&
      d.relative_path==="inputs/"+d.key+".json", "unique exact input name");
    names.add(d.key);
    const text=input(d.key+".json",d);
    inputBytes+=Buffer.byteLength(text,"utf8");
    requireValue(inputBytes<=4*MiB,"input aggregate cap");
    rawInputs[d.key]=text;
  }
  const runtime={schema:"p196.original196.fresh_constructor.node_runtime.v1",
    versions:process.versions,platform:process.platform,arch:process.arch,
    execArgv:process.execArgv,nodeExecutable:process.execPath,
    pid:process.pid,source_plan:pin(planRaw),input_bytes:inputBytes};
  writeOnce("node_runtime.json",JSON.stringify(runtime,null,2)+"\n",MiB);
  writeOnce("constructor_entered.json",JSON.stringify({
    schema:"p196.original196.fresh_constructor.invocation_claim.v1",
    constructor_invocations:1,node_invocations:1,automatic_retry:false,
    fresh_start_only:true,old_frontier_restored:false,limits:LIMITS,
    no_proof_acceptance:true
  },null,2)+"\n",MiB);
  entered=true;
  const result=constructFreshOriginal196(Object.freeze(rawInputs),LIMITS);
  requireValue(result && result.schema==="p196.symbol8.original196.sparse_sink_construction_result.v1" &&
    ["CLOSED_LABEL_MODEL_UNVERIFIED","PARTIAL_RESOURCE_LIMIT_UNVERIFIED",
      "FINITE_CONSTRAINT_CONTRADICTION_UNVERIFIED"].includes(result.status),
    "complete untrusted constructor result schema");
  requireValue(result.proofAcceptance===false && result.LeanCandidateCompiled===false &&
    result.original196Resolved===false && result.oldFrontierRestored===false,
    "constructor cannot assert proof acceptance");
  const complete=JSON.stringify(result);
  const resultPin=writeOnce("construction_result.json",complete,128*MiB);
  const receipt={schema:"p196.original196.fresh_constructor.driver_receipt.v1",
    status:"COMPLETE_UNVERIFIED_CONSTRUCTION_RESULT_WRITTEN",result_status:result.status,
    result:resultPin,constructor_invocations:1,node_invocations:1,
    exact_queues_and_cursors_in_result:true,proof_acceptance:false,compiled:false,
    original196_resolved:false,Numeric11_FULL:null,Sink_FULL:null};
  writeOnce("node_receipt.json",JSON.stringify(receipt,null,2)+"\n",MiB);
  process.stdout.write(JSON.stringify(receipt)+"\n");
} catch(error) {
  const detail={schema:"p196.original196.fresh_constructor.driver_error.v1",
    status:"CONSTRUCTION_OR_SERIALIZATION_FAILED_NO_ACCEPTANCE",
    error_class:String(error && error.name || "Error").slice(0,128),
    message:String(error && error.message || error).slice(0,8192),
    stack:String(error && error.stack || "").slice(0,32768),
    constructor_invocations:entered?1:0,node_invocations:1,
    complete_result_claimed:false,proof_acceptance:false,compiled:false,
    original196_resolved:false,automatic_retry:false};
  try { writeOnce("node_error.json",JSON.stringify(detail,null,2)+"\n",MiB); } catch {}
  process.stderr.write(detail.error_class+": "+detail.message+"\n");
  process.exitCode=1;
}
