"use strict";
function verifyCopy239FinalBindingDelta(input,U) {
 const checks=[],C=(name,v)=>{checks.push({name,pass:!!v});if(!v)throw Error(name);};
 const pin=x=>({bytes:x.bytes,git_blob:x.git_blob||x.computed_git_blob,sha256:x.sha256});
 const record=s=>pin(U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)));
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const r=n=>input.records[n],j=n=>JSON.parse(r(n).raw);
 const expect={
  index:"bdab01dd2d90af541ab02d54c780165141bc1cd6",
  workflow:"4441ca7d7ebba8ded2c24e724d675dab5a22f7d4",
  exporter:"35a42e6feb4783fe16ff245365669bf7c540da2b",
  root_review:"657b3859361abdd690455b05647a313171247e48",
  old_workflow:"5c7c2650a360c4aedf1f2f07c375df19fefc9d45",
  inverse:"cf4d317d93fbdbb141b13960f10d6a0626442b4b",
  activation:"a680e05cf8830162b95f7c7093bfac6c62a9e57e",
  actual_error:"2c358fd716905e408c9e1a3782bd726d3221d4a4"
 };
 C("scope-source-only",input.schema==="p196-copy239-final-binding-independent-source-input-v1"&&input.status==="SOURCE_ONLY_NO_EXPORTER_EXECUTION");
 C("no-old200-or-runtime-actions",input.prior200_executed===false&&input.Python_executed===false&&input.Python_AST_executed===false&&input.exporter_executed===false&&input.provider_requests===0&&input.native_runs===0&&input.ref_mutations===0&&input.future_execution===null);
 for(const [n,git] of Object.entries(expect))C("exact-full-body:"+n,eq(record(r(n).raw),pin(r(n).record))&&record(r(n).raw).git_blob===git);
 C("byte-utility-pinned",eq(record(input.utility.body),pin(input.utility.record)));
 const W=r("workflow").raw,O=r("old_workflow").raw,E=r("exporter").raw,D=j("inverse"),A=j("activation"),R=j("root_review"),I=j("index"),F=j("actual_error");
 const anchor=D.one_insertion.before,addition=D.one_insertion.insertion,at=O.indexOf(anchor);
 C("single-insertion-anchor",at>=0&&O.indexOf(anchor,at+anchor.length)<0&&W.split(addition).length===2);
 C("complete-forward-workflow",O.slice(0,at)+addition+O.slice(at)===W);
 C("complete-inverse-workflow",W.replace(addition,"")===O);
 C("delta-before-after-identities",eq(pin(D.old_workflow),record(O))&&eq(pin(D.new_workflow),record(W)));
 C("new-step-only-always-read-export",addition.startsWith("      - name: Export exact final copy custody\n        if: always()\n        shell: bash\n"));
 C("exporter-SHA-before-invocation",addition.includes(record(E).sha256+"  research/checkpoints/serotine90-zero-gap-predecessor/historical239-primary320-copy-delivery/export_final_binding.py")&&addition.indexOf("sha256sum -c -")<addition.indexOf("timeout --signal"));
 C("ten-TERM-plus-two-KILL",addition.includes("timeout --signal=TERM --kill-after=2s 10s python3 "));
 C("copy-before-export-before-upload",W.indexOf("      - name: Copy only authenticated historical bytes")<W.indexOf("      - name: Export exact final copy custody")&&W.indexOf("      - name: Export exact final copy custody")<W.indexOf(anchor));
 C("unchanged-copy-timeout-and-token-step",O.includes("timeout --signal=TERM --kill-after=10s 3590s")&&W.replace(addition,"")===O&&!addition.includes("GITHUB_TOKEN"));
 C("always-upload-preserved",W.slice(W.indexOf(anchor))===O.slice(at)&&W.slice(W.indexOf(anchor)).includes("if: always()")&&W.includes("include-hidden-files: true"));
 C("read-only-permissions-unchanged",W.includes("permissions:\n  contents: read\n  actions: read\n")&&!addition.includes("permissions:"));
 C("no-extra-trigger-or-native",!addition.includes("on:")&&!addition.includes("lean")&&!addition.includes("curl")&&!addition.includes("http"));
 C("exporter-exact-import-set",eq(E.split("\n").filter(l=>/^import |^from /.test(l)),["import base64","import hashlib","import json","import os","from pathlib import Path","import stat","import sys"]));
 C("one-fixed-final-binding-path",E.includes('path = Path(os.environ["RUNNER_TEMP"]) / "p196-historical239-copy-delivery-evidence" / "artifact-bindings.json"')&&E.split('path.open("rb")').length===2);
 C("bounded512KiB-read",E.includes("LIMIT = 524288")&&E.includes("raw = handle.read(LIMIT + 1)")&&E.includes("st.st_size > LIMIT")&&E.includes("len(raw) > LIMIT"));
 C("regular-nonsymlink-source",E.includes("path.is_symlink() or not stat.S_ISREG(st.st_mode)")&&E.includes("st = path.lstat()"));
 C("explicit-missing-record-no-acceptance",E.includes('emit("PRIMARY320_FINAL_MISSING", {"member": "artifact-bindings.json", "native_acceptance": False})')&&E.includes("raise SystemExit(0)"));
 C("opened-file-exact-read-length",E.includes("before = os.fstat(handle.fileno())")&&E.includes("after = os.fstat(handle.fileno())")&&E.includes("len(raw) != before.st_size"));
 C("opened-file-identity-stable",E.includes('fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")')&&E.includes("getattr(before, field) != getattr(after, field)"));
 C("whole-raw-digests",E.includes('hashlib.sha256(raw).hexdigest()')&&E.includes('hashlib.sha1(("blob " + str(len(raw)) + "\\0").encode("ascii") + raw).hexdigest()'));
 C("no-raw-JSON-reserialization",!E.includes("json.loads")&&!E.includes("json.load(")&&E.includes('base64.b64encode(part).decode("ascii")'));
 C("sixteenKiB-chunks",E.includes("CHUNK = 16384")&&E.includes("count = (len(raw) + CHUNK - 1) // CHUNK")&&E.includes("offset = number * CHUNK")&&E.includes("part = raw[offset:offset + CHUNK]"));
 C("matching-BEGIN-COMPLETE-header",E.includes('emit("PRIMARY320_FINAL_RAW_BEGIN", header)')&&E.includes('emit("PRIMARY320_FINAL_RAW_COMPLETE", header)')&&E.includes('"record": record, "chunks": count')&&E.includes('"chunk_bytes": CHUNK, "native_acceptance": False'));
 C("chunks-index-offset-length",E.includes('"index": number')&&E.includes('"offset": offset, "bytes": len(part), "base64":')&&E.includes("for number in range(count):"));
 C("flushed-console-only-writes",E.includes('flush=True)')&&!/\b(?:write_bytes|write_text|unlink|rename|replace|mkdir|rmdir|chmod|subprocess|requests|urllib|socket|urlopen|Popen)\b/.test(E)&&!E.includes('open("wb"'));
 C("activation-controller-and-spec-retained",pin(A.controller).git_blob===D.controller_unchanged&&pin(A.spec).git_blob===D.spec_unchanged&&D.controller_unchanged==="9edbaf5fe82bc67edf26b6324fb9e1f82bb1794a"&&D.spec_unchanged==="eb2e8831a9ed8cdb8f0c3f05f1f6c59bbaf5c501");
 C("activation-new-workflow-pin",eq(pin(A.workflow),record(W))&&R.new_workflow.git_blob===record(W).git_blob&&R.exporter.git_blob===record(E).git_blob);
 C("activation-remains-inactive",A.active===false&&["base_commit","source_peer_git_blob","delivery_mode","held_primary_path","held_body_search","primary_clearance","future_source_commit","future_run_id","future_job_id","future_attempt"].every(k=>A[k]===null));
 C("old-workflow-retained-publication",I.publication.some(p=>p.path.endsWith("/workflow.original.yml")&&p.sha===record(O).git_blob));
 C("all-six-publication-pins-closed",I.publication.length===6&&new Set(I.publication.map(p=>p.path)).size===6&&I.publication.every(p=>p.mode==="100644"&&p.type==="blob"&&Object.values(input.records).some(x=>record(x.raw).git_blob===p.sha)));
 C("Root-review-is-source-only",R.python_execution===false&&R.old_suite_reexecution===0&&R.future_execution===null);
 C("genuine-earlier-copy-failure",F.schema==="p196-historical239-copy-complete-custody-v1"&&F.status==="FAILED_COPY_NOT_ACCEPTANCE"&&F.error.message==="Wrong primary first-intake clearance"&&F.new_native_acceptance===false&&F.new_mathematical_credit===0);
 C("genuine-zero-primary-intakes",F.request_counts.current_primary_archive_endpoint===0&&F.request_counts.current_primary_metadata===0&&F.request_counts.current_primary_storage_transfer===0&&F.request_counts.historical_archive_endpoints===0&&F.request_counts.historical_metadata===0);
 C("one-current-job-metadata-observation",F.request_counts.current_attempt_job_metadata===1&&F.actual.run_id===52063155388&&F.actual.job_id===160980630104&&F.actual.attempt===1);
 C("genuine-failed-copy-used-same-controller-spec",F.files["current-input/copy_delivery.py"].git_blob===pin(A.controller).git_blob&&F.files["current-input/spec.json"].git_blob===pin(A.spec).git_blob);
 C("no-new-clearance-or-actual-success-fixture",A.primary_clearance===null&&I.future_source===null&&I.future_run===null&&I.future_job===null&&input.exporter_executed===false);
 return {
  schema:"p196-copy239-final-binding-independent-checks-v1",
  status:"PASS_SOURCE_ONLY_BOUNDED_OBSERVABILITY_DELTA",
  passed:checks.length,failed:0,checks,
  workflow:record(W),exporter:record(E),
  inverse:{workflow_insertions:1,forward:true,reverse:true},
  raw_limit_bytes:524288,raw_chunk_bytes:16384,maximum_raw_chunks:32,
  exporter_TERM_seconds:10,exporter_KILL_grace_seconds:2,
  concrete_blockers:[],old200_rerun:false,Python_executed:false,Python_AST_executed:false,
  provider_requests:0,native_runs:0,ref_mutations:0,
  actual_future_export_observation:null
 };
}

