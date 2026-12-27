#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-actual196-catalog-root-symmetry-ci01"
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
 assert p["schema"]=="d64b-catalog-one-cache-reviewed-lean-input-v1" and p["case_id"]==CASE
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
 parent_module="P196.FoldedDFAMonitor.Actual196StateRenaming"
 module="P196.FoldedDFAMonitor.Actual196CatalogRootSymmetry"
 assert p["order"]==[parent_module,module] and p["fresh_modules"]==[module] and p["leaf"]==module
 assert p["cache_count"]==p["cache_pack_count"]==1 and set(p["cached_objects"])=={parent_module}
 assert set(p["cache_authority"])=={"checked_dependency"}
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":1,"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==[module]
 assert p["solver_calls"]==p["original_Q_endpoint_count"]==0 and p["module_original_Q_counts"]=={module:0}
 assert p["selected_source_count"]==2 and p["selected_checked_parents"]==1 and p["selected_modules"]==[parent_module,module]
 assert p["cache_only_modules"]==[] and p["source_peer_pending"] is False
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
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==2 and expected["cached_objects"]==1 and len(expected["cache"])==1
 assert expected["order"]==p["order"] and expected["fresh_modules"]==p["fresh_modules"]
 assert expected["limits"]==p["limits"] and expected["allowed_axioms"]==p["allowed_axioms"]
 assert same_pin(expected["compiler_identity"],p["compiler_executable"])
 assert expected["toolchain_archive"]==p["toolchain_archive"]
 assert expected["total_audits"]==p["audit_count"]==5 and expected["original_Q_targets"]==0
 assert expected["completion_marker_count"]==p["completion_marker_count"]==1
 row=p["sources"][module];parent_row=p["sources"][parent_module]
 assert set(p["sources"])=={parent_module,module}
 assert row["kind"]=="new_uncompiled" and row["imports"]==[parent_module]
 assert parent_row["kind"]=="checked_dependency" and parent_row["imports"]==["Std"]
 for name,srow in p["sources"].items():
  assert srow["relative_path"]==module_path(name,".lean")
  assert same_pin(expected["sources"][name]["pin"],srow["pin"])
  assert expected["sources"][name]["path"]==srow["relative_path"] and expected["sources"][name]["imports"]==srow["imports"]
 assert same_pin(p["source"],row["pin"]) and p["source_sha256"]==row["pin"]["sha256"]
 assert p["new_sources"]=={module:row["pin"]}
 assert expected["module_audits"][module]["names"]==p["module_audits"][module]
 assert expected["module_audits"][module]["markers"]==p["module_markers"][module]
 index=json.loads((bundle/"cache_pack_index.json").read_bytes())
 assert index["schema"]=="d64b-one-checked-project-cache-index-v1"
 assert index["pack_count"]==index["selected_object_count"]==1 and len(index["packs"])==len(index["objects"])==1
 selected=json.loads((bundle/"source_closure.json").read_bytes())
 assert selected["order"]==[parent_module,module] and selected["counts"]=={"sources":2,"checked_project_dependencies":1,"new_uncompiled":1}
 for name,srow in p["sources"].items():
  assert same_pin(selected["sources"][name]["pin"],srow["pin"]) and selected["sources"][name]["imports"]==srow["imports"]
 source_rows=json.loads((bundle/"sources.json").read_bytes())["sources"]
 assert set(source_rows)=={parent_module,module};source_bytes={}
 for name in p["order"]:
  srow=p["sources"][name];b=source_rows[name]["body"].encode()
  exact(b,srow["pin"]);assert same_pin(source_rows[name]["pin"],srow["pin"])
  imports=[v for line in re.findall(r"^import ([^\n]+)$",b.decode(),re.M) for v in line.split()]
  assert imports==srow["imports"];source_bytes[name]=b
 text=source_bytes[module].decode()
 assert re.findall(r"^#print axioms ([^\n]+)$",text,re.M)==p["module_audits"][module]
 assert len(p["module_audits"][module])==len(set(p["module_audits"][module]))==5
 assert all(name.startswith("Actual196StateRenaming.CatalogSymmetry.") for name in p["module_audits"][module])
 assert p["module_markers"][module]==["D64B_ACTUAL196_CATALOG_ROOT_SYMMETRY01_COMPLETE"]
 assert re.findall(r"^#eval ([^\n]+)$",text,re.M)==['IO.println "D64B_ACTUAL196_CATALOG_ROOT_SYMMETRY01_COMPLETE"']
 contract=p["source_review_contract"]
 peer_raw=safe(bundle,contract["file"]).read_bytes();exact(peer_raw,contract["pin"]);peer=json.loads(peer_raw)
 assert peer["status"].startswith("PASS") and same_pin(resolve(peer,contract["source_selector"]),row["pin"])
 packet=json.loads((bundle/"source_review_packet.json").read_bytes())
 assert packet["module"]==module and same_pin(packet["source"],row["pin"])
 assert packet["complete_source"]==text and packet["status"]=="SOURCE_ONLY_UNCOMPILED_DEPENDENCY_HELD"
 assert packet["audits"]==p["module_audits"][module]
 assert packet["execution_authorized"] is False and packet["statement"]["helper171_integration"] is False
 # The sole reused project object is bound to the completed Std CI02 source and audits.
 prior=json.loads((bundle/"history/std_ci02/actual_outcome.json").read_bytes())
 prior_ret=json.loads((bundle/"history/std_ci02/actual_retention.json").read_bytes())
 authority=p["cache_authority"]["checked_dependency"]
 assert prior["case_id"]=="d64b-actual196-state-renaming-ci02" and prior["candidate"]==p["proposed_base"]["commit"]
 assert prior["tree"]==p["proposed_base"]["tree"] and prior["compiler_invocations"]==1
 assert prior["source_compilation_accepted"] is True and prior["accepted_module_count"]==prior["new_objects"]==prior["new_packs"]==1
 assert same_pin(authority["outcome"],p["controls"]["history/std_ci02/actual_outcome.json"])
 assert same_pin(authority["retention"],p["controls"]["history/std_ci02/actual_retention.json"])
 assert len(prior["results"])==1 and prior["results"][0]["returncode"]==0 and prior["results"][0]["wall_timeout"] is False and prior["results"][0]["error"] is None
 result=prior["results"][0];cached=p["cached_objects"][parent_module]
 assert result["module"]==parent_module and same_pin(result["source"],parent_row["pin"]) and same_pin(result["output"],cached["pin"])
 assert same_pin(prior["source"],parent_row["pin"]) and same_pin(prior_ret["source"],parent_row["pin"])
 assert prior_ret["source_compilation_accepted"] is True and prior_ret["compiler_replay_of_accepted_source_permitted"] is False
 assert len(prior_ret["new_accepted_objects"])==len(prior_ret["new_accepted_packs"])==1
 assert prior_ret["new_accepted_objects"][0]["module"]==parent_module
 assert same_pin(prior_ret["new_accepted_objects"][0]["source"],parent_row["pin"])
 assert same_pin(prior_ret["new_accepted_objects"][0]["object"],cached["pin"])
 assert len(prior_ret["accepted_audits"])==9
 assert all(set(a["axioms"])<=set(p["allowed_axioms"]) for a in prior_ret["accepted_audits"])
 assert len({a["name"] for a in prior_ret["accepted_audits"]})==9
 pack_row=index["packs"][0];object_row=index["objects"][0]
 assert pack_row["module"]==object_row["module"]==parent_module and pack_row["part"]==pack_row["parts"]==1
 assert same_pin(pack_row["pin"],prior_ret["new_accepted_packs"][0])
 assert same_pin(pack_row["source"],parent_row["pin"]) and same_pin(pack_row["object"],cached["pin"])
 assert same_pin(object_row["source"],parent_row["pin"]) and same_pin(object_row["object"],cached["pin"])
 assert object_row["parts"]==cached["parts"]==[pack_row["file"]]
 assert expected["cache"][0]["module"]==parent_module
 assert same_pin(expected["cache"][0]["source"],parent_row["pin"]) and same_pin(expected["cache"][0]["object"],cached["pin"])
 assert same_pin(expected["cache"][0]["pack"],pack_row["pin"])
 packed_path=safe(bundle,pack_row["file"])
 assert packed_path.stat().st_size==pack_row["pin"]["bytes"]<=1000000
 packed_bytes=packed_path.read_bytes();exact(packed_bytes,pack_row["pin"]);packed=json.loads(packed_bytes)
 assert packed["module"]==parent_module and packed["part"]==packed["parts"]==1
 assert packed["encoding"]=="gzip-mtime0-base64" and packed["Lean_returncode"]==0 and packed["audit_passed"] is True and packed["dependency_rebuild"] is False
 assert same_pin(packed["source"],parent_row["pin"]) and same_pin(packed["object"],cached["pin"])
 assert same_pin(packed["compressed"],pack_row["compressed"])
 assert packed["compressed"]["bytes"]<=1000000 and cached["pin"]["bytes"]<=2000000
 assert len(packed["data"])==4*((packed["compressed"]["bytes"]+2)//3)
 compressed=base64.b64decode(packed["data"],validate=True);exact(compressed,packed["compressed"])
 with gzip.GzipFile(fileobj=io.BytesIO(compressed),mode="rb") as archive_object:
  object_bytes=archive_object.read(cached["pin"]["bytes"]+1)
  assert not archive_object.read(1),"extra unbounded object data"
 exact(object_bytes,cached["pin"])
 # Root alone supplies the executable release and the independent runtime peer.
 release_raw=(bundle/"root_ci_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"]
 assert same_pin(release["input"],identity(raw)) and same_pin(release["runner"],p["controls"]["runner.py"])
 assert release["fresh_modules"]==[module] and release["new_sources"]=={module:row["pin"]}
 assert release["compiler_invocations"]==1 and release["dependency_rebuilds"]==release["retries"]==release["solver_calls"]==0
 assert release["limits"]==p["limits"] and release["sole_parent"]==p["proposed_base"]["commit"]
 assert release["cached_dependencies"]==1 and release["cache_packs"]==1
 runtime_raw=(bundle/"reviews/independent_runtime_review.json").read_bytes()
 exact(runtime_raw,release["runtime_peer"]);runtime=json.loads(runtime_raw)
 assert runtime["status"].startswith("PASS") and same_pin(runtime["input"],identity(raw))
 assert same_pin(runtime["source"],row["pin"]) and runtime["execution_authorized"] is False
 assert shutil.disk_usage(work.parent).free>1000000000
 work.mkdir();(work/"sources").mkdir();(work/"cache").mkdir()
 for name in p["order"]:
  out=safe(work/"sources",p["sources"][name]["relative_path"]);out.parent.mkdir(parents=True,exist_ok=True)
  with out.open("xb") as f:f.write(source_bytes[name]);f.flush();os.fsync(f.fileno())
 cache_path=safe(work/"cache",module_path(parent_module,".olean"));cache_path.parent.mkdir(parents=True,exist_ok=True)
 with cache_path.open("xb") as f:f.write(object_bytes);f.flush();os.fsync(f.fileno())
 cache={parent_module:{"path":str(cache_path),"pin":cached["pin"]}}
 restored={"module":parent_module,"source":parent_row["pin"],"object":identity(object_bytes),"pack":pack_row["pin"],"authority":authority,"compiler_invocations":0,"dependency_rebuild":False}
 with (work/"cache_restoration.jsonl").open("x",encoding="utf-8") as f:
  f.write(json.dumps(restored,separators=(",",":"))+"\n");f.flush();os.fsync(f.fileno())
 put(work/"preflight.json",{"status":"PASS_PORTABLE_CATALOG_ONE_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"runtime_peer":identity(runtime_raw),"source_peer":identity(peer_raw),"compiler_executable":identity(compiler.read_bytes()),"toolchain_archive":observed_archive,"source_count":2,"cache_count":1,"pack_count":1,"fresh_modules":[module],"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"solver_calls":0,"original_operations":0,"project_cache_availability_claim":True})
 return p,cache,work/"sources",work/"build",work/"run"
