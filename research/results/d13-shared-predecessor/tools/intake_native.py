from pathlib import Path, PurePosixPath
import base64,gzip,hashlib,io,json,re,zlib
R=Path("/tmp/p196_d13_shared_predecessor01")
A=R/"attempt01"; P=A/"payload"
O=Path("/tmp/p196_frontier_shared_predecessor_publication01")
D="research/results/d13-shared-predecessor"
M="P196.UniformSixRelaxationProbe.SharedPredecessorWindow"
S="cd071f1df7f1acd0a3fc51d099aa4520dabad50cc0a9f5a657601a2702725def"
B="e56ef865a15a43e59fe964bd56ee0d8342b3012919b8b189a4d937a1754f858c"
H="cf6aff30b8256eeff5e045bc8456b23744202f37a39560a956fdec2913db33bc"
J="492d7b1f759a7b2e7de6403176c1bec9f1ce8e9a7a1982beb283e148fef32573"
sha=lambda b:hashlib.sha256(b).hexdigest()
def checked(p,h,n=None):
 p=Path(p); assert p.is_file() and not p.is_symlink(),str(p)
 b=p.read_bytes(); assert sha(b)==h,(str(p),sha(b),h)
 if n is not None: assert len(b)==n,(str(p),len(b),n)
 return b
def bind(p):
 b=Path(p).read_bytes(); return {"path":str(p),"sha256":sha(b),"bytes":len(b)}
def js(v): return (json.dumps(v,indent=2,ensure_ascii=False)+"\n").encode()
files=[]
def put(rel,b):
 if isinstance(b,str): b=b.encode()
 p=O/rel; p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists(): assert p.read_bytes()==b,"different existing publication file"
 else:
  with p.open("xb") as f:f.write(b)
 x={"path":rel,"local_path":str(p),"sha256":sha(b),"bytes":len(b),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
 files.append(x); return x
master=checked(A/"strict-object-verification.json",H)
target=checked(A/"target-0.json",J)
m=json.loads(master); t=json.loads(target)
c=json.loads(checked(R/"config.json",m["config_sha256"]))
assert m["status"]==t["status"]=="passed" and m["targets"]=={M:t}
assert m["completed_targets"]==[M]
assert m["old_module_compilations"]==m["old_module_replays"]==0
assert m["strict_objects_and_replayed_objects_identical"] is True
for k in ["source_unchanged","object_unchanged","object_unchanged_after_replay","strict_object_and_replayed_object_identical"]:assert t[k] is True
source=checked(t["source"],S,6189)
assert source==checked(R/"SharedPredecessorWindow.lean",S,6189)
obj=checked(t["object"],B,1001232)
assert t["source_sha256"]==S and t["object_sha256"]==B
ep=["UniformSixRelaxationProbe.SharedPredecessorWindow."+s for s in ["supportedDecidable","fields_supported","first228_supported"]]
assert t["endpoints"]==ep
assert t["axioms"]==t["build_axioms"]=={e:["propext","Quot.sound"] for e in ep}
actions=[]
for k,n in [("build","strict-build-0"),("replay","official-same-object-replay-0"),("endpoint_audit","audit-imported-endpoints-0")]:
 a=t[k]; assert json.loads((A/(n+".json")).read_text())==a
 assert a["exit_code"]==0 and a["status"]=="passed" and not a["wall_timeout"]
 assert a["LEAN_NUM_THREADS"]=="1" and len(a["cpu_affinity"])==1
 assert a["cpu_limit_seconds"]==1200 and a["wall_limit_seconds"]==1210 and a["address_space_limit_bytes"]==8589934592
 assert a["LEAN_PATH"]==str(P/"lib") and a["cwd"]==str(P/"sources")
 log=checked(a["log"],a["log_sha256"]); assert Path(a["log"])==A/(n+".log")
 if k!="replay":
  assert "-j1" in a["command"] and "-DwarningAsError=true" in a["command"]
  found={}
  for line in log.decode().splitlines():
   f=re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]",line); assert f,line
   found[f[1]]=[x.strip() for x in f[2].split(",") if x.strip()]
  assert found==t["axioms"]
 else:assert a["command"][-1]==M and len(a["command"])==2
 actions.append(a)
assert m["actions"]==actions
assert t["build"]["command"][-3:]==["-o",t["object"],t["source"]]
checked(t["build"]["command"][0],m["compiler_sha256"])
checked(t["replay"]["command"][0],m["checker_sha256"])
assert m["compiler_sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
assert m["checker_sha256"]=="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
assert m["checker_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f"
checked(A/"AuditTarget0.lean",t["audit_source_sha256"])
checked(R/"accepted_helpers.py",m["helper_sha256"])
restore=Path("/tmp/p196_d13_boundary_recovery_1345/RESTORE.json")
checked(restore,m["restore_sha256"])
ctx=m["context"]; assert ctx["modules"]==c["modules"] and ctx["input_files"]==c["files"]
assert len(ctx["modules"])==130 and len(ctx["input_files"])==439
for rel,b in ctx["input_files"].items():
 q=PurePosixPath(rel); assert not q.is_absolute() and ".." not in q.parts
 checked(P/rel,b["sha256"],b.get("bytes"))
for mod,b in ctx["modules"].items():
 checked(P/b["source"],b["source_sha256"]); checked(P/b["object"],b["object_sha256"])
 assert b["new_compilation"] is False
reach=set()
def visit(x):
 if not x.startswith("P196.") or x in reach:return
 assert x in ctx["modules"]; reach.add(x)
 for y in ctx["modules"][x]["imports"]:visit(y)
for x in c["targets"][M]["imports"]:visit(x)
assert sorted(reach)==ctx["reachable_project_dependencies"] and len(reach)==117
assert m["object_byte_counts"]=={M:len(obj)}
put("lean/P196/UniformSixRelaxationProbe/SharedPredecessorWindow.lean",source)
for n in ["strict-object-verification.json","target-0.json","strict-build-0.json","strict-build-0.log","official-same-object-replay-0.json","official-same-object-replay-0.log","audit-imported-endpoints-0.json","audit-imported-endpoints-0.log","AuditTarget0.lean"]:
 put(D+"/native/attempt01/"+n,(A/n).read_bytes())
for n in ["verify.py","accepted_helpers.py","config.json"]:put(D+"/native/gate/"+n,(R/n).read_bytes())
put(D+"/native/gate/RESTORE.json",restore.read_bytes())
put(D+"/dependency-context.json",js(ctx))
hist=Path("/workspace/scratch/d13daec297ef/spatial_left/shared_predecessor_window02")
for n in ["SOURCE_STAGE.json","SOURCE01_SEMANTIC_REVIEW.json","SOURCE02_ADAPTER_REVIEW.json","SOURCE01_TO_SOURCE02_INSERTION.txt"]:
 put(D+"/history/"+n,(hist/n).read_bytes())
old=Path("/workspace/scratch/d13daec297ef/spatial_left/shared_predecessor_window01/lean/P196/UniformSixRelaxationProbe/SharedPredecessorWindow.lean")
put(D+"/history/SharedPredecessorWindow_source01.lean",checked(old,"415f43631fdc941faf0f9500b7b07264d80b64de1ca7b7373b7ef8e3a506f37f",5793))
buf=io.BytesIO()
with gzip.GzipFile(filename="",mode="wb",compresslevel=9,fileobj=buf,mtime=0) as g:g.write(obj)
gz=buf.getvalue(); enc=base64.encodebytes(gz)
assert gz[4:8]==b"\0"*4 and gzip.decompress(base64.b64decode(b"".join(enc.splitlines()),validate=True))==obj
ename="SharedPredecessorWindow.olean.gz.b64"
put(D+"/portable/"+ename,enc)
portable={"schema":"p196-exact-accepted-object-v1","status":"COPIED_FROM_ACTUAL_NATIVE_STRICT_REPLAY_AUDIT_PASS",
 "module":M,"native_gate_session_reported_by_root":35429,
 "source":{"sha256":S,"bytes":len(source),"repository_path":"lean/P196/UniformSixRelaxationProbe/SharedPredecessorWindow.lean","actual_process_path":t["source"]},
 "object":{"sha256":B,"bytes":len(obj),"module_path":"P196/UniformSixRelaxationProbe/SharedPredecessorWindow.olean","actual_process_path":t["object"]},
 "gzip":{"sha256":sha(gz),"bytes":len(gz),"mtime":0,"filename":"","level":9,"zlib_version":zlib.ZLIB_VERSION},
 "encoding":{"file":ename,"format":"gzip, then RFC4648 base64 with 76-column LF wrapping","sha256":sha(enc),"bytes":len(enc)},
 "raw_master":{"repository_path":D+"/native/attempt01/strict-object-verification.json","sha256":H,"bytes":len(master)},
 "raw_target":{"repository_path":D+"/native/attempt01/target-0.json","sha256":J,"bytes":len(target)},
 "actions":{k:t[k] for k in ["build","replay","endpoint_audit"]},"axioms":t["axioms"],
 "dependency_context":{"source_object_pairs":130,"reachable":117,"input_files":439,"repository_path":D+"/dependency-context.json"},
 "round_trip_object_sha256":sha(gzip.decompress(gz)),"raw_receipts_rewritten":False,"original_process_paths_changed":False,
 "compiler_executed_for_encoding":False,"checker_executed_for_encoding":False,
 "scope":"Necessary finite actual predecessor support; no completeness, realization converse, hidden periodicity, cap-existence or P196 verdict."}
put(D+"/portable/object.json",js(portable))
put(D+"/portable/restore_object.py",checked("/tmp/p196_frontier_cloud_materialization/permanent_objects/zero/portable/restore_object.py","d4c40aa3cbde90c031c30ba489da115c66c9873c41fb8b001a5e4798bf675dc8",1410))
intake={"schema":"p196-native-intake-v1","status":"ACTUAL_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT_PASS",
 "module":M,"source":bind(t["source"]),"object":bind(t["object"]),
 "raw_master":bind(A/"strict-object-verification.json"),"raw_target":bind(A/"target-0.json"),
 "target_equals_master_selector":True,"master_selector":["targets",M],
 "raw_action_files_match_target_and_master":True,"actual_log_hashes_and_axiom_inventories_match":True,
 "source_and_object_rehashed_after_acceptance":True,"all_439_input_files_rehashed":True,
 "exact_dependency_pairs_rehashed":130,"reachable_project_dependencies":117,
 "compiler_binary_rehashed":True,"checker_binary_rehashed":True,
 "config":bind(R/"config.json"),"executed_controller":bind(R/"verify.py"),
 "accepted_helper":bind(R/"accepted_helpers.py"),"original_context_restore":bind(restore),
 "raw_process_paths_changed":False,"receipt_rewriting":False,
 "proof_calls_during_intake":0,"query_calls":0,"old_proof_builds":0,"old_proof_replays":0,
 "limits":"Necessary local support only; no converse, hidden periodicity, family nonexistence or P196 resolution."}
put(D+"/INTAKE.json",js(intake))
readme="""# SharedPredecessorWindow: accepted necessary physical support

The exact source passed its first strict Lean4.19 build, official replay of the same emitted object, and imported audits of all three public symbols. Original native receipts and process paths are preserved verbatim.

For an even-start four-row window of actual Fields.Laws, the observed c-1 column and its actual low/high carries admit three finite hidden coefficient/inlet states from the SAME absolute c-2 column. The relation retains three quotient equalities, both observed even equations, the hidden even-output interval and the exact hidden odd update. The observed middle odd equation is deliberately omitted and can be supplied separately by a consumer.

The generic theorem retains t+3<=T, c+2<M and origin(u)+3<=c throughout the four rows. All bounds are at t,t+1,t+2<T; the final target may equal T. The First228 theorem derives physical Laws and width from the original predicate.

Source SHA256: cd071f1df7f1acd0a3fc51d099aa4520dabad50cc0a9f5a657601a2702725def.
Object SHA256: e56ef865a15a43e59fe964bd56ee0d8342b3012919b8b189a4d937a1754f858c (1001232 bytes).

Strict build24.143191198s; same-object official replay8.294157765s; imported audit0.575635934s. All exits0. All three symbols have only propext and Quot.sound. One CPU/thread,8GiB,1200CPU/1210wall limits, warningAsError enabled.

Public symbols:
- UniformSixRelaxationProbe.SharedPredecessorWindow.supportedDecidable
- UniformSixRelaxationProbe.SharedPredecessorWindow.fields_supported
- UniformSixRelaxationProbe.SharedPredecessorWindow.first228_supported

The130 accepted pairs, including117 reachable project imports, were reused unchanged. No old proof was rebuilt or replayed. Intake rehashed all439 frozen inputs, target source/object, original action logs and runtime binaries. Finite existential decidability reuses the core bounded-natural decision procedure.

History retains the uncompiled first draft, its physical review, the sole396-byte constructive decision adapter and its independent review. Source01 was never compiled; no failed gate was hidden or relabeled.

Portable object restoration uses deterministic gzip/base64 and the included copy-only restore script. Supply an object root with the exact dependency objects from dependency-context.json. Restoration invokes no compiler/checker and never rewrites original receipt paths.

This is necessity only. No completeness, physical-realization converse, periodic hidden state, cap-existence, family exclusion or P196 verdict is claimed. Prior candidate-only program97d80de8 at issue481/8035300993 is credited without a new query. Full source coordination/history: issue481/8036346036.
"""
put(D+"/README.md",readme)
put(D+"/tools/intake_native.py",Path(__file__).read_bytes())
prepared={"schema":"p196-publication-prepared-v1","status":"EXACT_ACCEPTED_NATIVE_PACKET_READY","module":M,
 "parent_commit":"1ab8f92388c29cbaac331181bd449693b03dce09","branch":"research/d13-shared-predecessor","files":files.copy(),
 "master_sha256":H,"target_sha256":J,"source_sha256":S,"object_sha256":B,"object_bytes":len(obj),
 "source_object_reuse_is_copy_only":True,"proof_calls":0,"query_calls":0,"main_changes":False}
put("PREPARED.json",js(prepared))
print(json.dumps({"status":prepared["status"],"files":len(prepared["files"]),"publication_bytes":sum(f["bytes"] for f in prepared["files"]),
 "object_bytes":len(obj),"gzip_bytes":len(gz),"base64_bytes":len(enc),"prepared":bind(O/"PREPARED.json"),"intake":bind(O/D/"INTAKE.json")},indent=2))
