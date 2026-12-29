/* Inert derivative: one separately reserved PARTIAL continuation call only.
 * The reviewed outer coordinator authenticates Root controls, complete predecessor
 * custody, current provider job identity and all executed sources before Node entry.
 * No fresh constructor, exporter, Lean, fixture, archive or network call is made here.
 */
import fs from "node:fs";
import path from "node:path";
import { createHash } from "node:crypto";

const MiB = 1024 * 1024;
const OUTPUT = "/home/runner/work/_temp/p196-original196-partial-continuation-0001-output";
const PREDECESSOR = "/home/runner/work/_temp/p196-original196-partial-continuation-0001-input/prior_result.json";
const PACKAGE = "/home/runner/work/p196-algorithm/p196-algorithm/reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/partial_continuation_0001/hosted_continuation_0001";
const SOURCE_SET = Object.freeze([
  {
    "path": "source/original196_partial_continuation.mjs",
    "bytes": 36813,
    "sha256": "6adf87f41b4ede563f8b6df9320ae1b42af4f6f484c3bdee070c4fb0e4fcf607",
    "git_blob": "dde9dae9b9f3f4cb6890696055ba32b8e80c25e1"
  },
  {
    "path": "source/lengthfive_symbol8_supplier.mjs",
    "bytes": 13538,
    "sha256": "004c3f46c5e9dc26030867b157d7241812586d3fa6ca417da4e9ec7009fe5712",
    "git_blob": "30aab49ee8fed8088a527e925b187b23a2e46b57"
  },
  {
    "path": "source/symbol8_legacy_binding.mjs",
    "bytes": 2059,
    "sha256": "2bce347d6ecd4d9e547daf276bcffc9b5d26311d606ce137d058c4bd718023f0",
    "git_blob": "53a1d6438bf64d4e9f9172b1fd66a2bc7fc4bd80"
  },
  {
    "path": "source/symbol8_transport.mjs",
    "bytes": 4950,
    "sha256": "1ee3acd7f6359715e41782f43a64804fbc6c98dfc82aad148a7a2ba177d0ed6f",
    "git_blob": "b02f523694f3ac9064f3f86903dcce4b28c13489"
  }
]);
const CUMULATIVE_FIELDS = Object.freeze(["maxActions","maxProductRows","maxSafetyRows",
  "maxImplications","maxForcedSlots","maxForbiddenSlots"]);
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
  const fd=fs.openSync(path.join(OUTPUT,name),fs.constants.O_WRONLY|fs.constants.O_CREAT|fs.constants.O_EXCL,0o600);
  try { fs.writeFileSync(fd,raw); fs.fsyncSync(fd); } finally { fs.closeSync(fd); }
  return pin(raw);
}

function boundedBytes(filename, cap) {
  const fd=fs.openSync(filename,fs.constants.O_RDONLY|fs.constants.O_NOFOLLOW);
  try {
    const before=fs.fstatSync(fd);
    requireValue(before.isFile() && before.size<=cap,"bounded regular owned file");
    const bytes=fs.readFileSync(fd),after=fs.fstatSync(fd);
    requireValue(before.size===after.size && before.mtimeMs===after.mtimeMs &&
      before.ctimeMs===after.ctimeMs && bytes.length===before.size,"stable complete owned file");
    return bytes;
  } finally { fs.closeSync(fd); }
}
function pinnedText(filename, expected, cap) {
  const bytes=boundedBytes(filename,cap);
  requireValue(exact(pin(bytes),expected),"whole pinned file identity");
  const value=bytes.toString("utf8");
  requireValue(Buffer.from(value,"utf8").equals(bytes),"exact pinned UTF8");
  return value;
}
function same(a,b) {
  if(a===b)return true;
  if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;
  if(Array.isArray(a)!==Array.isArray(b))return false;
  const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();
  return ak.length===bk.length && ak.every((k,i)=>k===bk[i]&&same(a[k],b[k]));
}

let entered = false;
try {
  requireValue(process.argv.length===4 &&
    process.argv[2]===path.join(PACKAGE,"continuation_plan.json") &&
    process.argv[3]===OUTPUT,"exact continuation driver arguments");
  const contextPath=path.join(OUTPUT,"call_context.json");
  const contextBytes=boundedBytes(contextPath,MiB);
  requireValue(contextBytes.length<=MiB,"call-context bound");
  const context=JSON.parse(contextBytes.toString("utf8"));
  requireValue(context.schema==="p196.original196.partial_continuation.hosted_call_context.v1" &&
    context.status==="EXACT_CURRENT_CONTINUATION_CALL_CONTEXT_VERIFIED" &&
    context.outer_admission_verified===true && context.current_actual &&
    Number.isSafeInteger(context.current_actual.job_id) && context.current_actual.job_id>0,
    "reviewed outer caller must authenticate current numeric provider job");
  const planText=pinnedText(process.argv[2],context.current_plan,MiB);
  const plan=JSON.parse(planText);
  requireValue(plan.schema==="p196.original196.partial_continuation.hosted_plan.v1" &&
    plan.scope==="original196-partial-continuation-0001" &&
    plan.status==="READY_FOR_SINGLE_ROOT_RESERVED_CONTINUATION" &&
    plan.execution_authorized===true && plan.source_only===false,
    "inactive preparation cannot enter");
  const limits=plan.cumulative_limits;
  requireValue(limits && CUMULATIVE_FIELDS.every(k=>Number.isSafeInteger(limits[k])&&limits[k]>0) &&
    limits.maxActions<=Math.floor((Number.MAX_SAFE_INTEGER-1)/2) &&
    limits.maxWallMilliseconds===120000,"exact prospective cumulative caps and wall segment");
  requireValue(same(plan.computational_sources,SOURCE_SET) &&
    plan.input_manifest_git==="7377792510207de4a38c496a39b1e9aaaeb06a26" &&
    plan.input_manifest_sha256==="fa9e04445accd48bdf51d66265256b2aae7ac19ffff8b7300c061dd205710199",
    "exact frozen source and input-manifest identity");
  for(const d of SOURCE_SET)pinnedText(path.join(PACKAGE,d.path),d,MiB);
  requireValue(Array.isArray(plan.inputs)&&plan.inputs.length===7,"seven exact inputs");
  const rawInputs=Object.create(null),names=new Set();
  let inputBytes=0;
  for(const d of plan.inputs) {
    requireValue(typeof d.key==="string"&&!names.has(d.key)&&
      d.relative_path==="inputs/"+d.key+".json","unique exact input name");
    names.add(d.key);
    const value=input(d.key+".json",d);
    inputBytes+=Buffer.byteLength(value,"utf8");
    requireValue(inputBytes<=4*MiB,"input aggregate cap");
    rawInputs[d.key]=value;
  }
  const authorityRaw=pinnedText(path.join(OUTPUT,"Root_continuation_binding.json"),
    context.continuation_authority,128*1024);
  const runtimeRaw=pinnedText(path.join(OUTPUT,"runtime_identity.json"),
    context.runtime_identity,MiB);
  const runtimeIdentity=JSON.parse(runtimeRaw);
  requireValue(same(runtimeIdentity.actual,context.current_actual),"same outer current provider tuple");
  const priorRaw=pinnedText(PREDECESSOR,context.predecessor_result,128*MiB);
  requireValue(same(context.predecessor_result,plan.predecessor.result),
    "same complete predecessor pin before entry");
  const runtime={schema:"p196.original196.partial_continuation.node_runtime.v1",
    versions:process.versions,platform:process.platform,arch:process.arch,
    execArgv:process.execArgv,nodeExecutable:process.execPath,pid:process.pid,
    source_plan:pin(Buffer.from(planText,"utf8")),call_context:pin(contextBytes),
    predecessor:context.predecessor_result,input_bytes:inputBytes};
  writeOnce("node_runtime.json",JSON.stringify(runtime,null,2)+"\n",MiB);
  const imported=await import("./original196_partial_continuation.mjs");
  requireValue(typeof imported.resumePartialOriginal196==="function","exact continuation export");
  writeOnce("continuation_entered.json",JSON.stringify({
    schema:"p196.original196.partial_continuation.invocation_claim.v1",
    continuation_invocations:1,fresh_constructor_invocations:0,node_invocations:1,
    automatic_retry:false,complete_predecessor:context.predecessor_result,
    authority:context.continuation_authority,limits,
    old_actual_scopes_reentered:false,no_proof_acceptance:true
  },null,2)+"\n",MiB);
  entered=true;
  const output=imported.resumePartialOriginal196(Object.freeze(rawInputs),Object.freeze(limits),
    priorRaw,authorityRaw,context.continuation_authority,runtimeIdentity);
  requireValue(output&&Object.keys(output).sort().join(",")==="continuationReceipt,result",
    "exact continuation envelope");
  const {result,continuationReceipt}=output;
  requireValue(result&&result.schema==="p196.symbol8.original196.sparse_sink_construction_result.v1"&&
    ["CLOSED_LABEL_MODEL_UNVERIFIED","PARTIAL_RESOURCE_LIMIT_UNVERIFIED",
      "FINITE_CONSTRAINT_CONTRADICTION_UNVERIFIED"].includes(result.status),
    "complete untrusted continuation result");
  requireValue(result.proofAcceptance===false&&result.LeanCandidateCompiled===false&&
    result.original196Resolved===false&&result.oldFrontierRestored===false,
    "continuation cannot assert mathematical acceptance");
  requireValue(continuationReceipt&&
    continuationReceipt.schema==="p196.symbol8.original196.partial_continuation.receipt.v1"&&
    continuationReceipt.status==="CONTINUATION_COMPLETED_UNVERIFIED"&&
    continuationReceipt.resultWholePin===null&&continuationReceipt.proofAcceptance===false,
    "unchanged unverified continuation receipt");
  const summary={schema:"p196.original196.partial_continuation.state_summary.v1",
    status:"COMPLETE_RETURNED_STATE_SUMMARY_UNVERIFIED",
    result_schema:result.schema,result_status:result.status,stopReason:result.stopReason,
    contradiction:result.contradiction,bindings:result.bindings,
    supplierBindings:result.supplierBindings,capacities:result.capacities,
    seedSlot:result.seedSlot,limits:result.limits,counts:result.counts,cursors:result.cursors,
    array_lengths:{physicalStates:result.physicalStates.length,productRows:result.productRows.length,
      safetyRows:result.safetyRows.length,implications:result.implications.length,
      forcedSlots:result.forcedSlots.length,forbiddenSlots:result.forbiddenSlots.length},
    elapsedMilliseconds:result.elapsedMilliseconds,resourceContract:result.resourceContract,
    current_actual:context.current_actual,predecessor:context.predecessor_result,
    whole_result_pin:null,whole_result_binding:"PENDING_COMPLETE_SERIALIZATION_AND_DRIVER_RECEIPT",
    summary_does_not_replace_full_predecessor:true,proofAcceptance:false,
    LeanCandidateCompiled:false,original196Resolved:false,oldFrontierRestored:false};
  const summaryPin=writeOnce("state_summary.json",JSON.stringify(summary,null,2)+"\n",MiB);
  const resultPin=writeOnce("construction_result.json",JSON.stringify(result),128*MiB);
  const continuationPin=writeOnce("continuation_receipt.json",
    JSON.stringify(continuationReceipt,null,2)+"\n",MiB);
  const receipt={schema:"p196.original196.partial_continuation.driver_receipt.v1",
    status:"COMPLETE_UNVERIFIED_CONTINUATION_RESULT_WRITTEN",result_status:result.status,
    result:resultPin,continuation_receipt:continuationPin,state_summary:summaryPin,
    predecessor:context.predecessor_result,current_actual:context.current_actual,
    authority:context.continuation_authority,continuation_invocations:1,
    fresh_constructor_invocations:0,node_invocations:1,
    exact_queues_and_cursors_in_result:true,proof_acceptance:false,compiled:false,
    original196_resolved:false,automatic_retry:false,old_actual_scopes_reentered:false};
  writeOnce("node_receipt.json",JSON.stringify(receipt,null,2)+"\n",MiB);
  process.stdout.write(JSON.stringify(receipt)+"\n");
} catch(error) {
  const detail={schema:"p196.original196.partial_continuation.driver_error.v1",
    status:"CONTINUATION_OR_SERIALIZATION_FAILED_NO_ACCEPTANCE",
    error_class:String(error && error.name || "Error").slice(0,128),
    message:String(error && error.message || error).slice(0,8192),
    stack:String(error && error.stack || "").slice(0,32768),
    continuation_invocations:entered?1:0,fresh_constructor_invocations:0,node_invocations:1,
    complete_result_claimed:false,proof_acceptance:false,compiled:false,
    original196_resolved:false,automatic_retry:false};
  try { writeOnce("node_error.json",JSON.stringify(detail,null,2)+"\n",MiB); } catch {}
  process.stderr.write(detail.error_class+": "+detail.message+"\n");
  process.exitCode=1;
}
