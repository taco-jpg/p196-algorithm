#!/usr/bin/env python3
"""Source-bound publication recovery; no Lean build, proof replay, or ledger write."""
import argparse, hashlib, importlib.util, json, os, shutil, subprocess
from pathlib import Path

PRIMARY = "a92c73d7dc2e22ddcfe2d2324a1a93283c28473e"
DIRECTORY = "reports/research/Native22ClauseBinding"
PINS = {
 "native22-clause-binding-verification.json": "75ff5d3f2e6900aad470a55c726c94e3f4c12387b614e90c31cb0de6e2590aad",
 "native22-clause-binding-verification.log": "44c40314ae662a2234c0df925f79ef39c7e0ae30ec91f03eed80c742bc708dcd",
 "owned-binding-cache-products/retention.json": "d4f10b27a454d9581ed8d28568b58c984e9f556bcafdce5a9be11c47228ca373",
 "owned-binding-cache-products/input_publication_manifest.json": "19046fb5c0fc754eac0578a59d9ba03330ba59dcb97a143d9da33ce0341a986c",
 "native22-binding-import-post-gate-readback.json": "d11eb74a7a3fd80c72f173bbc18702683b224420e1b5136f51794bd60d7ba762",
}
def need(ok, message):
 if not ok: raise ValueError(message)

def main():
 p=argparse.ArgumentParser()
 for name in ("root","primary-root","bundle-root","receipt"): p.add_argument("--"+name,type=Path,required=True)
 a=p.parse_args()
 need(__debug__,"Python optimization is forbidden")
 need(not a.receipt.exists(),"Use a fresh recovery receipt")
 root,primary,bundle=a.root.resolve(),a.primary_root.resolve(),a.bundle_root.resolve()
 hp=Path(__file__).with_name("accepted_object_transfer.py")
 need(hashlib.sha256(hp.read_bytes()).hexdigest()=="70af44bf223aef377d65a04277f4379218e14b21b8d04099b3d172bd9c62f060","Transfer helper differs")
 spec=importlib.util.spec_from_file_location("transfer",hp);h=importlib.util.module_from_spec(spec);spec.loader.exec_module(h)
 result={"schema":"p196-binding80-publication-recovery-v1","status":"STARTED","primary_run_id":51640241323,
         "primary_source_commit":PRIMARY,"new_project_compilations":0,"new_official_kernel_replays":0,
         "ledger_writes":0,"new_proof_acceptance":False}
 h.write_receipt(a.receipt,result)
 try:
  def git(*args): return subprocess.check_output(["git","-C",str(root),*args],text=True).strip()
  subprocess.run(["git","-C",str(root),"merge-base","--is-ancestor",PRIMARY,"HEAD"],check=True)
  need(not git("diff","--name-only",PRIMARY,"--","lean","tools"),"Mathematical inputs/canonical tools changed")
  need(not git("ls-files","--others","--exclude-standard","--","lean","tools"),"Untracked Lean/tool input")
  for name,digest in PINS.items(): need(h.sha_file(h.confined(primary,name))==digest,"Primary artifact differs: "+name)
  report=json.loads((primary/"native22-clause-binding-verification.json").read_bytes())
  raw=(primary/"owned-binding-cache-products/input_publication_manifest.json").read_bytes()
  need(raw==(root/DIRECTORY/"publication_manifest.json").read_bytes(),"Publication input changed")
  publication=json.loads(raw);rows={r["module"]:r for r in publication["modules"]}
  keys=report["phases"]["kernel_replay"]["accepted_module_keys"]
  need(report["status"]=="passed" and not report["errors"] and report["source_commit"]==PRIMARY,"Primary gate incomplete")
  need(len(rows)==80 and set(rows)==set(keys)==set(report["requested_build_modules"]),"Primary80 scope differs")
  need(report["phases"]["axioms"]["endpoint_entries_checked"]==159,"Primary endpoint count differs")
  toolchain=(root/"lean/lean-toolchain").read_bytes()
  need(toolchain.decode().strip()==report["toolchain"]=="leanprover/lean4:v4.19.0","Toolchain differs")
  need(h.sha_file(root/"tools/verify.py")==report["verification_script_sha256"],"Verifier differs")
  for name,digest in report["verification_support_sha256"].items():
   need(h.sha_file(h.confined(root/"tools",name))==digest,"Canonical support differs")
  braw=(bundle/"full_import_bundle.json").read_bytes()
  need(h.sha_bytes(braw)=="9888504514086269e9bc9acd783583e9390dde1856f9e4f04b0d5b909689c956","Import bundle changed")
  imports=json.loads(braw);post=json.loads((primary/"native22-binding-import-post-gate-readback.json").read_bytes())
  expected={f["cache_path"]:f["sha256"] for r in imports["modules"] for f in r["files"]}
  actual={r["cache_path"]:r["sha256"] for r in post["actions"]}
  need(len(expected)==len(actual)==len(post["actions"])==1138 and expected==actual,"Original import comparisons differ")
  need(all(x["action"]=="reused-identical" and x["backup"] is None for x in post["actions"]),"Original import product changed")
  need(post["error"]=="Stale optional Lake file remains: lean/.lake/build/lib/lean/P196/FoldedDFAMonitor/Native22Refutation/CoreData.olean.hash","Original failure differs")
  retained=json.loads((primary/"owned-binding-cache-products/retention.json").read_bytes())["modules"]
  need(len(retained)==80 and {r["module"] for r in retained}==set(rows),"Retained module set differs")
  ledger=root/"lean/.lake/kernel-replay-ok.json";ledger_before=h.sha_file(ledger) if ledger.exists() else None
  pending=[];checked=[]
  for row in retained:
   module=row["module"];wanted=rows[module];source=h.confined(root,wanted["path"])
   need(h.sha_file(source)==row["source_sha256"]==wanted["source_sha256"]==report["source_modules_sha256"][module],"Source differs")
   need(git("rev-parse","HEAD:"+wanted["path"])==wanted["git_blob"],"Source Git blob differs")
   files={}
   for f in row["files"]:
    name=f["path"];incoming=h.confined(primary,"owned-binding-cache-products/files/"+name);target=h.confined(root,name)
    need(name not in files and incoming.stat().st_size==f["bytes"] and h.sha_file(incoming)==f["sha256"],"Retained bytes differ")
    need(not target.exists() or h.sha_file(target)==f["sha256"],"Conflicting owned product")
    files[name]=incoming;pending.append((incoming,target,f))
   rel="lean/.lake/build/lib/lean/"+module.replace(".","/");ir="lean/.lake/build/ir/"+module.replace(".","/")
   need(set(files)=={rel+e for e in (".olean",".ilean",".trace",".olean.hash",".ilean.hash")}|{ir+".c",ir+".c.hash"},"Product coverage differs")
   need(h.replay_key(toolchain,files[rel+".olean"],files[rel+".trace"])==keys[module],"Official accepted key differs")
   checked.append({"module":module,"source_sha256":row["source_sha256"],"accepted_key":keys[module]})
  need(len(pending)==560,"Product count differs")
  for incoming,target,identity in pending:
   if not target.exists(): h.install_file(incoming,target,identity)
   need(h.sha_file(target)==identity["sha256"],"Installed product differs")
  for row in checked:
   paths=h.object_paths(root,row["module"])
   need(h.replay_key(toolchain,paths[".olean"],paths[".trace"])==row["accepted_key"],"Installed accepted key differs")
  need((h.sha_file(ledger) if ledger.exists() else None)==ledger_before,"Ledger changed")
  for name in ("native22-clause-binding-verification.json","native22-clause-binding-verification.log"):
   shutil.copyfile(primary/name,Path(os.environ["RUNNER_TEMP"])/name)
  incident=root/DIRECTORY/"recovery/original_post_gate_readback.json"
  need(not incident.exists(),"Refusing to overwrite original failure evidence")
  incident.write_bytes((primary/"native22-binding-import-post-gate-readback.json").read_bytes())
  result.update(status="PASS_EXACT_PRIMARY_PROOF_PRODUCTS_RECOVERED",primary_report_sha256=PINS["native22-clause-binding-verification.json"],
                recovered_accepted_modules=checked,recovered_product_files=560,primary_fresh_official_replays=80,
                primary_axiom_audits=159,original_identical_import_comparisons=1138,
                original_CoreData_sidecar_bytes="UNAVAILABLE_NOT_EXPORTED_NOT_INVENTED",
                ledger_sha256_before_and_after=ledger_before)
 except Exception as error:
  result.update(status="FAILED_OR_INCOMPLETE",error=str(error));raise
 finally: h.write_receipt(a.receipt,result)

if __name__=="__main__": main()
