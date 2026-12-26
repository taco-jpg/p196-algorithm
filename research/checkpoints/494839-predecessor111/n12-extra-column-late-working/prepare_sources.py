from pathlib import Path
import hashlib,json,re
BASE=Path("/workspace/scratch/494839441414")
ROOT=BASE/"frontier_phase29_n12_tree_certificate"
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(b)
def dump(j):return (json.dumps(j,sort_keys=True,indent=2)+"\n").encode()
data_path=BASE/"cp99_root/N12_EXTRA_BAD_VK_LEVELS.json"
data_raw=data_path.read_bytes();data=json.loads(data_raw)
assert pin(data_raw)["git_blob"]=="b4877d6cdff250cf8daaf9a0cd68a419e9d712ed"
tree_path=BASE/"cp99_root/src/P196/W20ScalarT240/Terminal22N12BadElevenTrees.lean"
tree_raw=tree_path.read_bytes();tree=tree_raw.decode()
assert pin(tree_raw)["git_blob"]=="e8e26b4a8b72185bc02a261e73cab555dd33e504"
seed_path=BASE/"cp99_root/src/P196/W20ScalarT240/Terminal22N12BadElevenSeedSupport.lean"
seed_raw=seed_path.read_bytes()
assert pin(seed_raw)["git_blob"]=="240f7b8f7044c76352ee392d4ea02fca5bbfd5ad"
object_pins={}
for name,expected in [("Terminal22N12BadElevenTrees","f0106c0fc8f0347b5562ef3c97b4a1c32aaf5a61"),("Terminal22N12BadElevenSeedSupport","c4638d5db45ce7705d610c960c0dcf82608c3dd6")]:
 p=BASE/"cp99_root/lib/lean/P196/W20ScalarT240"/(name+".olean");q=pin(p.read_bytes());assert q["git_blob"]==expected;object_pins[name]=q
checks=[];sources={};parts={}
for s in range(22,37):
 block=tree.split(f"def tree{s} : PrefixTree :=",1)[1].split(f"def at{s}",1)[0]
 literals=[json.loads(x) for x in re.findall(r"\[[0-9, ]*\]",block)]
 assert literals==data["levels"][str(s)],s
 checks.append({"phase":s,"count":len(literals),"complete_saved_list_exact":True})
for s in range(29,36):
 rows=data["levels"][str(s)]
 chunks=[rows[i:i+8] for i in range(0,len(rows),8)]
 name=f"Terminal29N12BadElevenStep{s}"
 out=["import P196.W20ScalarT240.Terminal22N12BadElevenSeedSupport","",f"namespace W20ScalarT240.{name}","open PrefixTreeMembership Terminal22N12BadElevenTrees Terminal22N12BadElevenSeedSupport","set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 20000000","set_option maxRecDepth 100000","","/-- Exact contiguous pieces of the saved source list. No state enumeration. -/"]
 for i,chunk in enumerate(chunks):
  literal=json.dumps(chunk,separators=(",",":"))
  out += [f"private def piece{i} : List (List Nat) := {literal}","",f"private theorem part{i} : treeStepClaim {s} piece{i} tree{s+1} (targetGuard {s+1}) := by","  unfold treeStepClaim","  decide +kernel","",f"#print axioms part{i}",""]
 concat=" ++ ".join(f"piece{i}" for i in range(len(chunks)))
 out += [f"/-- Complete phase{s} transition certificate, including both actual omitted-carry values. -/",f"theorem phase{s} : treeStepClaim {s} at{s} tree{s+1} (targetGuard {s+1}) := by",f"  have partition : at{s} = {concat} := by","    decide +kernel","  rw [partition]"]
 expr=f"part{len(chunks)-1}"
 for i in range(len(chunks)-2,-1,-1):
  expr=f"append_step {s} _ _ tree{s+1} (targetGuard {s+1}) part{i} ({expr})"
 out += ["  exact "+expr,"",f"#print axioms phase{s}",f"end W20ScalarT240.{name}",""]
 raw="\n".join(out).encode()
 write(ROOT/"src/P196/W20ScalarT240"/(name+".lean"),raw)
 sources[name]=pin(raw);parts[str(s)]={"states":len(rows),"pieces":len(chunks),"chunk_limit":8,"chunk_lengths":[len(x) for x in chunks]}
name="Terminal29N12BadElevenPhase36Support"
out=[f"import P196.W20ScalarT240.Terminal29N12BadElevenStep{s}" for s in range(29,36)]
out += ["",f"namespace W20ScalarT240.{name}","open PrefixTreeMembership Terminal22N12BadElevenTrees","set_option autoImplicit false",""]
for s in range(29,36):
 out += [f"theorem phase{s} : treeStepClaim {s} at{s} tree{s+1} (targetGuard {s+1}) :=",f"  Terminal29N12BadElevenStep{s}.phase{s}","",f"#print axioms phase{s}",""]
out += [f"end W20ScalarT240.{name}",""]
raw="\n".join(out).encode();write(ROOT/"src/P196/W20ScalarT240"/(name+".lean"),raw);sources[name]=pin(raw)
old_runner=(BASE/"frontier_phase29_n12_certificate/run_new_module.py").read_text()
runner=old_runner.replace('ROOT = Path("/workspace/scratch/494839441414/frontier_phase29_n12_certificate")','ROOT = Path("/workspace/scratch/494839441414/frontier_phase29_n12_tree_certificate")',1)
start=runner.index("ALLOWED = ");end=runner.index("\n",start)
runner=runner[:start]+"ALLOWED = "+repr(set(sources))+runner[end:]
write(ROOT/"run_new_module.py",runner.encode())
assert tree_path.read_bytes()==tree_raw and data_path.read_bytes()==data_raw and seed_path.read_bytes()==seed_raw
report={"schema":"p196-n12-bad-eleven-phase29-source-construction-v1","status":"SOURCE_ONLY_WAITING_FOR_ROOT_FIRST_HALF_COMPILATION","data":pin(data_raw),"tree_source":pin(tree_raw),"seed_source":pin(seed_raw),"original_dependency_objects":object_pins,"all15_list_identity_checks":checks,"phase_parts":parts,"sources":sources,"runner":pin(runner.encode()),"new_transition_evaluations_in_authoring":0,"kernel_certificate_execution_pending":True,"dependency_compiles":0,"successful_source_repeats":0}
write(ROOT/"SOURCE_CONSTRUCTION.json",dump(report))
print(json.dumps({"status":report["status"],"sources":sources,"parts":parts,"construction":pin(dump(report))},sort_keys=True))
