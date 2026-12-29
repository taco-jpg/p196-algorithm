CONSTANTS={"selection_path":"/workspace/scratch/0650993c5835/.native-route-artifacts/MergeTwentyAfterThirdSelection-1798548021814.txt","selection_pin":{"git_blob":"c300cfea6c3eaaa6726455016060b258779a1ae7","computed_git_blob":"c300cfea6c3eaaa6726455016060b258779a1ae7","sha256":"250fab8bf28c85ebe16956b8740753879aa3cfa2abb5af8272214529dbbb0eb4","bytes":58756,"readback":"EXACT"},"context_path":"/workspace/scratch/0650993c5835/.p196-runtime/merged195-provider-context/CONTEXT.json","context_pin":{"git_blob":"13545c515fd66c8757f097423c6956db812e48af","computed_git_blob":"13545c515fd66c8757f097423c6956db812e48af","sha256":"acd895220458c534e2602fe68167484b2ed6b74e441cf1c529224819f862c957","bytes":1893662,"readback":"EXACT"},"driver":{"path":"/workspace/scratch/0650993c5835/.root-epsilon-native/run_new_module_v2.py","identity":{"bytes":7150,"sha256":"5b38f1b474ed496878d6b7e4ca64d253146c0c7e3de31d363b06812997929c3c","git_blob":"5a71515cfdbac70270d96f7bea2f2409b959f4d8"}},"lean_root":"/workspace/scratch/p196-shared-runtime419-599/lean-4.19.0-linux","checker":"/workspace/scratch/p196-shared-runtime419-599/bin/lean4checker","runtime":{"lean":{"bytes":8880,"git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d","sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"},"checker":{"bytes":154840392,"git_blob":"a7fa18115acdb60eb49cd24ca18c66b7f6222b4d","sha256":"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"}},"session":"root781-cp515-merged20-001","accepted_prefix":[{"ordinal":1,"module":"P196.Direct196Nongrowth.Earlier000S12DelayedLower","receipt_path":"/workspace/scratch/0650993c5835/.p196-runtime/merged20-new-evidence/root781-cp515-merged20-001/01-Earlier000S12DelayedLower/RESULT.json","receipt_identity":{"bytes":5897,"sha256":"a07509f89411b5baf379c2ce7b314aef2774c334568b63dc4482b0ce47d87158","git_blob":"8b516025f0338947ce60d87388dd6a937accf20f"},"lib_path":"/workspace/scratch/0650993c5835/.p196-runtime/merged20-new-evidence/root781-cp515-merged20-001/01-Earlier000S12DelayedLower/lib"},{"ordinal":2,"module":"P196.Direct196Nongrowth.Earlier000S12ForcedThreeOlder","receipt_path":"/workspace/scratch/0650993c5835/.p196-runtime/merged20-new-evidence/root781-cp515-merged20-001/02-Earlier000S12ForcedThreeOlder/RESULT.json","receipt_identity":{"bytes":5876,"sha256":"bd8d21e5db9359202b72fc20e1fdac5b177b55ce4c15e4f810c5739ef73c67df","git_blob":"7bced0d6e5f0d43a7d07a20571f502be0331dd6b"},"lib_path":"/workspace/scratch/0650993c5835/.p196-runtime/merged20-new-evidence/root781-cp515-merged20-001/02-Earlier000S12ForcedThreeOlder/lib"},{"ordinal":3,"module":"P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction","receipt_path":"/workspace/scratch/0650993c5835/.root-epsilon-native/merged20-ten-repair-v1/RESULT.json","receipt_identity":{"bytes":5514,"sha256":"793890575ed832b49df595b552035edd672a6a65bf4f898b4dc53d07f384d128","git_blob":"55221bdb0f0c322a9d16f496b00ad53f4de7c89e"},"lib_path":"/workspace/scratch/0650993c5835/.root-epsilon-native/merged20-ten-repair-v1/lib"}],"original_failed":{"ordinal":3,"module":"P196.Direct196Nongrowth.Earlier000S12FifthTenObstruction","receipt_path":"/workspace/scratch/0650993c5835/.p196-runtime/merged20-new-evidence/root781-cp515-merged20-001/03-Earlier000S12FifthTenObstruction/RESULT.json","receipt_identity":{"bytes":3025,"sha256":"116f02129d546a3872ab56d3b8211daa972d2720a9dc472a7ebdc7d77b29a292","git_blob":"32351c1fa1ca6e05c49bee573516a85ce564cdd3"},"source":{"bytes":5329,"git_blob":"07ffbf50fc20ffcf58f7dab4f2318aa715e36b1a","sha256":"67745418324a7a397952a309d4a3f528333530095de85dad9d44604679ff514a"},"audit":{"bytes":1833,"git_blob":"ae4a76a68524e2ee52abc3fc43480c914e8c53a4","sha256":"197491df5de0a48122cb6fc8bd26d1481fd1aeec926d1037891167689ff8dc62"}},"source_repair_peer":{"git_blob":"4da27453b793dd302c2e1acb879e3bf1f1e1d498","computed_git_blob":"4da27453b793dd302c2e1acb879e3bf1f1e1d498","sha256":"7a779987ed9f6764845327932a15abb9f38ba2ed8d4afb09885b187f1bf57948","bytes":3062,"readback":"EXACT"}}
import argparse,hashlib,json,pathlib,re
P=pathlib.Path;ROOT=P("/workspace/scratch/0650993c5835")
def ident(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def check(path,want):
 got=ident(P(path).read_bytes())
 for k in ("bytes","sha256","git_blob"):
  if got[k]!=want[k]:raise RuntimeError("Identity mismatch "+str(path)+" "+k)
 return got
ap=argparse.ArgumentParser(description="Prepare one exact new-module JSON plan; never invoke a compiler.")
ap.add_argument("--ordinal",type=int,required=True);ap.add_argument("--source-commit",required=True);ap.add_argument("--session",required=True)
a=ap.parse_args()
if not 4<=a.ordinal<=20 or not re.fullmatch("[0-9a-f]{40}",a.source_commit) or a.session!=CONSTANTS["session"]:raise RuntimeError("Invalid continuation metadata or accepted ordinal")
check(CONSTANTS["selection_path"],CONSTANTS["selection_pin"]);check(CONSTANTS["context_path"],CONSTANTS["context_pin"]);check(CONSTANTS["driver"]["path"],CONSTANTS["driver"]["identity"])
selection=json.loads(P(CONSTANTS["selection_path"]).read_text());context=json.loads(P(CONSTANTS["context_path"]).read_text())
targets=selection["targets"];t=targets[a.ordinal-1]
failure=CONSTANTS["original_failed"];check(failure["receipt_path"],failure["receipt_identity"]);failed=json.loads(P(failure["receipt_path"]).read_text())
if failed["module"]!=failure["module"] or failed["status"]!="FAILED_OR_INTERRUPTED" or failed["source"]["identity"]!=failure["source"] or failed["audit"]["identity"]!=failure["audit"]:raise RuntimeError("Original failed attempt identity drift")
if len(failed["stages"])!=1 or failed["stages"][0]["stage"]!="compile" or failed["stages"][0]["returncode"]!=1 or failed["stages"][0].get("timeout"):raise RuntimeError("Original successful stage must not be repeated")
check(failed["stages"][0]["log"]["path"],failed["stages"][0]["log"]["identity"])
if t["module"] in {p["module"] for p in context["providers"]}:raise RuntimeError("Target already accepted")
root=ROOT/".p196-runtime"/"merged20-new-evidence"/a.session
def outpath(i,x):return root/(str(i).zfill(2)+"-"+x["module"].rsplit(".",1)[1])
prior=[]
for i,p in enumerate(targets[:a.ordinal-1],1):
 if i<=3:
  binding=CONSTANTS["accepted_prefix"][i-1]
  if binding["ordinal"]!=i or binding["module"]!=p["module"]:raise RuntimeError("Accepted prefix order drift")
  receipt=P(binding["receipt_path"]);check(receipt,binding["receipt_identity"]);out=receipt.parent
 else:out=outpath(i,p);receipt=out/"RESULT.json"
 r=json.loads(receipt.read_text())
 if r["status"]!="PASS" or r["module"]!=p["module"]:raise RuntimeError("Prior target not completely accepted")
 if [s["stage"] for s in r["stages"]]!=["compile","official-replay","imported-full-audit"] or any(s["returncode"] or s.get("timeout") for s in r["stages"]):raise RuntimeError("Prior exact three gates not accepted")
 if set(r["observed_axioms"])!=set(p["axiom_endpoints"]):raise RuntimeError("Prior endpoint scope drift")
 for kind in ("source","audit"):
  if r[kind]["identity"]!=p[kind]:raise RuntimeError("Prior source or audit selection drift")
 for kind in ("source","object","audit"):
  path=P(r[kind]["path"]).resolve(strict=True)
  if not path.is_relative_to(ROOT):raise RuntimeError("Prior member outside owned workspace")
  check(path,r[kind]["identity"])
 prior.append({"module":p["module"],"receipt_path":str(receipt),"receipt_identity":ident(receipt.read_bytes()),"lib_path":str(out/"lib")})
out=outpath(a.ordinal,t)
if out.exists():raise RuntimeError("Refusing any automatic retry or successful-stage repetition")
for kind in ("source","audit"):check(t["selected_paths"][kind]["path"],t[kind])
plan={"schema":"p196.new-module-three-gate-plan.v1","module":t["module"],"attempt":a.session+"-"+str(a.ordinal).zfill(2),"source_commit":a.source_commit,"lean_root":CONSTANTS["lean_root"],"checker":CONSTANTS["checker"],"runtime":CONSTANTS["runtime"],"context_receipt":CONSTANTS["context_path"],"context_pin":{k:CONSTANTS["context_pin"][k] for k in ("bytes","sha256","git_blob")},"source":t["selected_paths"]["source"],"audit":t["selected_paths"]["audit"],"imports":t["imports"],"endpoints":t["axiom_endpoints"],"accepted_new_modules":prior,"selection":CONSTANTS["selection_pin"],"source_peers":t["independent_source_reviews"],"scope":{"ordinal":a.ordinal,"modules_in_frozen_queue":20,"public_endpoints_in_queue":25,"new_gates_this_module":3,"accepted_provider_rebuilds":0,"accepted_provider_replays":0},"driver":CONSTANTS["driver"],"continuation":{"session":CONSTANTS["session"],"accepted_prefix":CONSTANTS["accepted_prefix"],"original_failed":CONSTANTS["original_failed"],"source_repair_peer":CONSTANTS["source_repair_peer"],"remaining_modules":17,"remaining_public_endpoints":19,"accepted_prefix_replays":0},"native_activation_owner":"ROOT_ONLY","measured_failure_policy":"Stop on any failure. Preserve partial stages. A source/audit repair or audit-only continuation requires its exact separate review; this composer never retries."}
plans=ROOT/".native-route-local"/"merged20-plans"/a.session;plans.mkdir(parents=True,exist_ok=True);path=plans/(str(a.ordinal).zfill(2)+".json")
if path.exists():raise RuntimeError("Refusing to overwrite an existing plan")
path.write_text(json.dumps(plan,indent=2,sort_keys=True)+"\n");root.mkdir(parents=True,exist_ok=True)
print(json.dumps({"plan":str(path),"plan_identity":ident(path.read_bytes()),"out":str(out),"command":["python3",CONSTANTS["driver"]["path"],"--plan",str(path),"--out",str(out)],"native_invocations":0}))
