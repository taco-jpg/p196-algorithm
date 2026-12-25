import json,pathlib,hashlib,zipfile
root=pathlib.Path("/tmp/p196_publication_compatible_pair_infrastructure_package"); plan=json.loads((root/"PACKAGE_PLAN.json").read_text()); out=pathlib.Path(plan["output"]); index={}
H=lambda b:hashlib.sha256(b).hexdigest()
def add(z,name,path,expected,expected_size):
 b=pathlib.Path(path).read_bytes(); assert H(b)==expected and len(b)==expected_size,(name,len(b)); z.writestr(name,b); index[name]={"sha256":expected,"bytes":expected_size}
with zipfile.ZipFile(out,"w",zipfile.ZIP_DEFLATED,compresslevel=6) as z:
 for x in plan["text_files"]:add(z,x["path"],x["native_path"],x["sha256"],x["bytes"])
 x=plan["failed_archive"];add(z,x["path"],x["native_path"],x["sha256"],x["bytes"])
 for name,pin in plan["failed_members"].items():add(z,"original/"+name,pathlib.Path(plan["failed_extracted_root"])/name,pin["sha256"],pin["bytes"])
 for name in ["PACKAGE_PLAN.json","BUILD_PACKAGE.py"]:
  p=root/name; b=p.read_bytes(); z.writestr(name,b); index[name]={"sha256":H(b),"bytes":len(b)}
 z.writestr("PACKAGE_INDEX.json",json.dumps(index,ensure_ascii=False,indent=2)+"\n")
with zipfile.ZipFile(out) as z:
 for name,pin in index.items():
  b=z.read(name); assert H(b)==pin["sha256"] and len(b)==pin["bytes"]
 names=z.namelist(); assert len(names)==len(set(names))
receipt={"schema":"p196.evidence-delta-package-preparation.v1","status":"PACKAGE_COPY_INTEGRITY_PASS","file":str(out),"sha256":H(out.read_bytes()),"bytes":out.stat().st_size,"members":len(names),"indexed_payloads":len(index),"original_failed_archive_unchanged":True,"infrastructure_failure_before_lean":True,"two_old_cached_objects_are_not_new_acceptance":True,"failed_target_acceptance_claimed":False,"new_compiler_invocations":0,"new_checker_invocations":0,"new_transition_evaluations":0}
(root/"PACKAGE_PREPARATION.json").write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+"\n"); print(json.dumps(receipt))
