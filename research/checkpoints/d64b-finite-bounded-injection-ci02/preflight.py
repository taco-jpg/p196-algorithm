#!/usr/bin/env python3
"""Validate one reviewed Std-only repair and its inert controls; never invoke Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-finite-bounded-injection-ci02"
FIELDS=("bytes","sha256","git_blob")
def identity(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def exact(b,p):
 q=identity(b)
 assert all(q[k]==p[k] for k in FIELDS),("identity mismatch",q,p)
 return q
def put(path,obj):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("x",encoding="utf-8") as f:
  json.dump(obj,f,ensure_ascii=False,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
def safe(root,relative):
 r=Path(relative)
 assert not r.is_absolute() and ".." not in r.parts,relative
 p=(root/r).resolve();p.relative_to(root.resolve())
 return p
def resolve(value,selector):
 for key in selector:value=value[key]
 return value
def module_path(module,suffix):
 assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module),module
 return module.replace(".","/")+suffix
def same_pin(a,b):
 return all(a[k]==b[k] for k in FIELDS)
def identity_file(path):
 size=path.stat().st_size;sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(size).encode()+b"\0");seen=0
 with path.open("rb") as f:
  for chunk in iter(lambda:f.read(1048576),b""):sha.update(chunk);git.update(chunk);seen+=len(chunk)
 assert seen==size
 return {"bytes":size,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
def prepare(bundle,work,compiler,meta):
 bundle=bundle.resolve();work=work.resolve();compiler=compiler.resolve()
 assert not work.exists(),"work directory already exists"
 raw=(bundle/"ci_input.json").read_bytes();p=json.loads(raw)
 assert p["schema"]=="d64b-std-only-single-reviewed-lean-input-v1" and p["case_id"]==CASE
 assert platform.system()=="Linux" and platform.machine() in ("x86_64","AMD64")
 assert meta["event"]=="push" and meta["repository"]==p["repository"]=="taco-jpg/p196-algorithm"
 assert meta["ref"]=="refs/heads/"+p["branch"] and p["branch"]=="research/"+CASE
 assert meta["run_attempt"]=="1" and re.fullmatch(r"[0-9a-f]{40}",meta["commit"])
 repo=bundle.parents[2]
 assert bundle==repo/p["archive_path"] and p["archive_path"]=="research/checkpoints/"+CASE
 def git_read(*args):
  return subprocess.run(["git",*args],cwd=repo,env={"PATH":"/usr/bin:/bin"},stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=10).stdout.decode()
 assert git_read("rev-parse","HEAD").strip()==meta["commit"],"checkout commit mismatch"
 header=git_read("cat-file","-p","HEAD").split("\n\n",1)[0]
 parents=[line[7:] for line in header.splitlines() if line.startswith("parent ")]
 assert parents==[p["proposed_base"]["commit"]],"sole expected parent"
 assert p["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"threads":1}
 assert p["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
 module="P196.FiniteBoundedInjection"
 assert p["order"]==p["fresh_modules"]==p["selected_modules"]==[module] and p["leaf"]==module
 assert p["cache_count"]==p["cache_pack_count"]==p["selected_checked_parents"]==0
 assert p["cached_objects"]==p["cache_authority"]=={} and p["cache_only_modules"]==[]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":1,"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==[module]
 assert p["solver_calls"]==p["original_Q_endpoint_count"]==0 and p["module_original_Q_counts"]=={module:0}
 assert p["selected_source_count"]==1 and p["source_peer_pending"] is False
 assert p["accepted_parent_recompilation_authorized"] is False
 assert p["toolchain"]=="leanprover/lean4:v4.19.0"
 tcroot=(work.parent/(CASE+"-toolchain")).resolve()
 assert compiler==tcroot/"lean-4.19.0-linux/bin/lean"
 archive=tcroot/"lean.tar.zst";observed_archive=identity_file(archive)
 assert observed_archive["bytes"]==p["toolchain_archive"]["bytes"]==343842845
 assert observed_archive["sha256"]==p["toolchain_archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 assert p["compiler_executable"]=={"git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d","sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","bytes":8880}
 assert (tcroot/"lean-4.19.0-linux/lib/lean/Std.olean").is_file(),"Std supplied by the verified release archive"
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 assert p["workflow_path"]==".github/workflows/"+CASE+".yml"
 row=p["sources"][module]
 assert set(p["sources"])=={module} and row["kind"]=="new_uncompiled" and row["imports"]==["Std"]
 assert row["relative_path"]==module_path(module,".lean")
 assert same_pin(p["source"],row["pin"]) and p["source_sha256"]==row["pin"]["sha256"]
 assert p["new_sources"]=={module:row["pin"]}
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==1 and expected["cached_objects"]==0 and expected["cache"]==[]
 assert expected["order"]==expected["fresh_modules"]==p["order"]
 assert expected["limits"]==p["limits"] and expected["allowed_axioms"]==p["allowed_axioms"]
 assert same_pin(expected["compiler_identity"],p["compiler_executable"]) and expected["toolchain_archive"]==p["toolchain_archive"]
 assert expected["total_audits"]==p["audit_count"]==1 and expected["original_Q_targets"]==0
 assert expected["completion_marker_count"]==p["completion_marker_count"]==1
 assert set(expected["sources"])=={module} and same_pin(expected["sources"][module]["pin"],row["pin"])
 assert expected["sources"][module]["path"]==row["relative_path"] and expected["sources"][module]["imports"]==["Std"]
 assert expected["module_audits"][module]["names"]==p["module_audits"][module]
 assert expected["module_audits"][module]["markers"]==p["module_markers"][module]
 index=json.loads((bundle/"cache_pack_index.json").read_bytes())
 assert index["schema"]=="d64b-zero-project-cache-index-v1"
 assert index["pack_count"]==index["selected_object_count"]==0 and index["packs"]==index["objects"]==[]
 selected=json.loads((bundle/"source_closure.json").read_bytes())
 assert selected["order"]==[module] and selected["counts"]=={"sources":1,"checked_project_dependencies":0,"new_uncompiled":1}
 assert set(selected["sources"])=={module} and same_pin(selected["sources"][module]["pin"],row["pin"])
 assert selected["sources"][module]["imports"]==["Std"]
 source_rows=json.loads((bundle/"sources.json").read_bytes())["sources"]
 assert set(source_rows)=={module}
 text=source_rows[module]["body"];source_bytes=text.encode()
 exact(source_bytes,row["pin"]);assert same_pin(source_rows[module]["pin"],row["pin"])
 imports=[v for line in re.findall(r"^import ([^\n]+)$",text,re.M) for v in line.split()]
 assert imports==["Std"]
 assert re.findall(r"^#print axioms ([^\n]+)$",text,re.M)==p["module_audits"][module]==["P196.FiniteBoundedInjection.bounded_injective_card"]
 assert p["module_markers"][module]==["D64B_FINITE_BOUNDED_INJECTION01_COMPLETE"]
 assert re.findall(r"^#eval ([^\n]+)$",text,re.M)==['IO.println "D64B_FINITE_BOUNDED_INJECTION01_COMPLETE"']
 contract=p["source_review_contract"]
 peer_raw=safe(bundle,contract["file"]).read_bytes();exact(peer_raw,contract["pin"]);peer=json.loads(peer_raw)
 assert peer["status"].startswith("PASS") and peer["source_review_passed"] is True
 assert same_pin(resolve(peer,contract["source_selector"]),row["pin"])
 assert resolve(peer,contract["checks_selector"])==contract["checks"]==36 and peer["checks_failed"]==[] and peer["review"]["invocations"]==1
 assert peer["execution_authorized"] is False and peer["kernel_accepted"] is False
 packet=json.loads((bundle/"source_review_packet.json").read_bytes())
 assert packet["module"]==module and same_pin(packet["source"],row["pin"]) and packet["complete_source"]==text
 assert packet["status"]=="SOURCE_ONLY_INDEPENDENT_REVIEW_PENDING" and packet["public_types_changed"]==0 and packet["source_change_count"]==1
 assert packet["kernel_accepted"] is False and packet["compiler_invocations"]==0
 assert same_pin(packet["source"],peer["source"]) and same_pin(packet["old_source"],peer["old_source"])
 # The failed CI01 candidate is the sole Git parent; it supplies no project cache.
 parent=json.loads((bundle/"history/count_ci01/actual_outcome.json").read_bytes())
 retained=json.loads((bundle/"history/count_ci01/actual_retention.json").read_bytes())
 parent_actual=json.loads((bundle/"history/count_ci01/actual_binding.json").read_bytes())
 assert parent["candidate"]==p["proposed_base"]["commit"] and parent["tree"]==p["proposed_base"]["tree"]
 assert parent["status"]=="SOURCE_REJECTED_NO_OBJECT" and parent["accepted_objects"]==0
 assert parent["compiler_invocations"]==1 and parent["project_cache_objects"]==parent["project_cache_packs"]==0
 assert parent["raw"]["returncode"]==1 and parent["raw"]["output"] is None and parent["raw"]["wall_timeout"] is False
 assert same_pin(parent["source"],packet["old_source"]) and same_pin(parent["raw"]["source"],packet["old_source"])
 assert same_pin(parent["repair_source"],row["pin"]) and same_pin(parent["repair_packet"],p["source_review_packet"])
 assert same_pin(p["parent_candidate_authority"]["outcome"],p["controls"]["history/count_ci01/actual_outcome.json"])
 assert same_pin(p["parent_candidate_authority"]["retention"],p["controls"]["history/count_ci01/actual_retention.json"])
 assert same_pin(p["parent_candidate_authority"]["actual"],p["controls"]["history/count_ci01/actual_binding.json"])
 assert same_pin(p["parent_candidate_authority"]["failure_log"],p["controls"]["history/count_ci01/compiler.log"])
 assert same_pin(parent["log"],p["parent_candidate_authority"]["failure_log"]) and same_pin(parent["raw"]["log"],parent["log"])
 assert same_pin(retained["outcome"],p["parent_candidate_authority"]["outcome"]) and same_pin(retained["actual"],p["parent_candidate_authority"]["actual"])
 assert retained["new_objects"]==retained["new_packs"]==0
 assert parent["original_consumed_once"] is True and retained["original_consumed_once"] is True
 assert parent["original_replay"] is False and retained["no_original_replay"] is True
 assert parent_actual["status"]=="PASS_EXACT_FAILED_ACTUAL_RUN" and parent_actual["checks_passed"]==33 and parent_actual["checks_failed"]==[]
 assert parent_actual["comparison_invocations"]==1 and parent_actual["original_replays"]==parent_actual["compiler_replays"]==0
 assert p["parent_candidate_authority"]["dependency_use"] is False and p["parent_candidate_authority"]["pack_retrieval"] is False
 release_raw=(bundle/"root_ci_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"]
 assert same_pin(release["input"],identity(raw)) and same_pin(release["runner"],p["controls"]["runner.py"])
 assert release["fresh_modules"]==[module] and release["new_sources"]=={module:row["pin"]}
 assert release["compiler_invocations"]==1 and release["dependency_rebuilds"]==release["retries"]==release["solver_calls"]==0
 assert release["limits"]==p["limits"] and release["sole_parent"]==p["proposed_base"]["commit"]
 assert release["cached_dependencies"]==release["cache_packs"]==0
 runtime_raw=(bundle/"reviews/independent_runtime_review.json").read_bytes()
 exact(runtime_raw,release["runtime_peer"]);runtime=json.loads(runtime_raw)
 assert runtime["status"].startswith("PASS") and same_pin(runtime["input"],identity(raw))
 assert same_pin(runtime["source"],row["pin"]) and runtime["execution_authorized"] is False
 assert shutil.disk_usage(work.parent).free>1000000000
 work.mkdir();(work/"sources").mkdir()
 out=safe(work/"sources",row["relative_path"]);out.parent.mkdir(parents=True,exist_ok=True)
 with out.open("xb") as f:f.write(source_bytes);f.flush();os.fsync(f.fileno())
 with (work/"cache_restoration.jsonl").open("x",encoding="utf-8") as f:f.flush();os.fsync(f.fileno())
 put(work/"preflight.json",{"status":"PASS_PORTABLE_STD_ONLY_ZERO_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"runtime_peer":identity(runtime_raw),"source_peer":identity(peer_raw),"compiler_executable":identity(compiler.read_bytes()),"toolchain_archive":observed_archive,"source_count":1,"cache_count":0,"pack_count":0,"fresh_modules":[module],"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"solver_calls":0,"original_operations":0,"project_cache_availability_claim":False})
 return p,{},work/"sources",work/"build",work/"run"
