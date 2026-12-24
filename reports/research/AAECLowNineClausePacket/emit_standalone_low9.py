#!/usr/bin/env python3
"""Standalone low-nine necessary clauses; no physical CNF, solver, or Lean build."""
from __future__ import annotations
import argparse, collections, gzip, hashlib, importlib.util, json, os
from pathlib import Path
import resource, shutil, sys, time
sys.dont_write_bytecode = True

NVARS, EXPECTED_ROWS, EXPECTED_LITERALS = 218112, 27360, 275310
PINS = {
 "inputs/variables.json": ("7e52bcbfdebdd16becbac05fa1022532efea90b96b882dbd698c5e495ce5f74e",238125),
 "providers/emit_zero_triple_clauses.py": ("40558653d59fdc17bfea69e2259b3eb83b0b09d0634be251d67a6e545423d392",4457),
 "providers/emit_aligned_parity_clauses.py": ("af87bfa92107627ce5a864bd5da0cb73a8b88cdd0b4ff8f6e6972a8bca069470",4519),
 "providers/emit_low_nine_clauses.py": ("7d0b2715d71de79302cf90bcbc2d71b795c7da561eeab54a0042e7380164693e",4540),
}
PROOFS = {
 "physical": {
  "module":"P196.UniformCapGluing.RightLowNineCells",
  "source":"e7acc9ce2c4876022c7cee2aa27e9f3b8f32e44d93102e516f4510279d80e15c",
  "object":"1e1f9d146c269dd6a6795d4f1fab7013ac8327adbaa9ddf2301d0f2360c126b9",
  "report":"dfabf1bba170c78f9e48adf6450895f666544ff045578ea520c6a2fc334eb235",
  "run":"51612924835","commit":"1f79ec8347b34e036089d829122db4ec768da1d9",
  "endpoints":["N76RightLowNineCells.physical_low_nine_cells",
               "N76RightLowNineCells.right228_low_nine_cells"]},
 "encoding": {
  "module":"P196.UniformCapGluing.RightLowNineEncoding",
  "source":"784cc4401f7afde3ca76dda6073bd98679c0e9d95106f0dbef550688590fcacc",
  "object":"c37405f4b464de11b1e3f1a0975a1a6cf59e65dd8b13360609802ef34a0dc3af",
  "report":"023bc6f973b95e96098c62181204778f94cbf3a5bbcc6b7470f5d5e1a51f1bbc",
  "run":"51614368670","commit":"236195b41f1b2351d35ef598453ebdaae42176bc",
  "endpoints":["N76RightLowNineEncoding.nineCube_exact",
               "N76RightLowNineEncoding.nineImageLiterals_exact",
               "N76RightLowNineEncoding.bitEqualityLiteral_refl",
               "N76RightLowNineEncoding.right228_low_nine_image_clause",
               "N76RightLowNineEncoding.right228_low_nine_pair_clause"]},
}

def digest(path):
 h=hashlib.sha256()
 with path.open("rb") as f:
  for b in iter(lambda:f.read(1<<20),b""): h.update(b)
 return h.hexdigest()

def record(path):
 return {"path":str(path),"bytes":path.stat().st_size,"sha256":digest(path)}

def pin(path,sha,size=None):
 path=path.resolve(strict=True)
 if not path.is_file(): raise ValueError(("not a file",str(path)))
 r=record(path)
 if r["sha256"]!=sha or (size is not None and r["bytes"]!=size):
  raise ValueError(("input changed",r,sha,size))
 return path,r

def child(root,relative):
 p=(root/relative).resolve(strict=True)
 if not p.is_relative_to(root): raise ValueError(("escaping input",relative))
 return p

def write_json(path,value):
 with path.open("x",encoding="utf-8",newline="\n") as f:
  json.dump(value,f,sort_keys=True,indent=2); f.write("\n")

def load_module(name,path):
 if name in sys.modules: raise ValueError(("already loaded",name))
 spec=importlib.util.spec_from_file_location(name,path)
 if spec is None or spec.loader is None: raise ValueError(("loader",name))
 module=importlib.util.module_from_spec(spec);sys.modules[name]=module
 spec.loader.exec_module(module)
 if Path(module.__file__).resolve()!=path: raise ValueError(("module origin",name))
 return module

def report_binding(name,path):
 p=PROOFS[name]; path,r=pin(path,p["report"])
 d=json.loads(path.read_text(encoding="utf-8")); t=d["targets"][p["module"]]
 if d.get("status")!="passed" or d.get("errors")!=[]:
  raise ValueError(("report not accepted",name))
 if d["source_commit"]!=p["commit"] or d["run_id"]!=p["run"]:
  raise ValueError(("report provenance",name))
 if t.get("passed") is not True or t.get("source_unchanged") is not True:
  raise ValueError(("target not accepted",name))
 if t["source_sha256"]!=p["source"] or any(t[k]!=p["object"] for k in
    ("olean_sha256","compiled_olean_sha256","post_replay_olean_sha256")):
  raise ValueError(("same object binding",name))
 if [s["step"] for s in t["steps"]]!=["compile","kernel_replay"] or any(
    s.get("exit")!=0 or s.get("native_returncode")!=0 for s in t["steps"]):
  raise ValueError(("native steps",name))
 if set(t["axioms"])!=set(p["endpoints"]) or any(
    not set(a)<= {"propext","Quot.sound"} for a in t["axioms"].values()):
  raise ValueError(("axiom inventory",name))
 return path,r

def line(clause):
 return (" ".join(map(str,clause))+(" " if clause else "")+"0\n").encode("ascii")

def limits():
 for kind,maximum in ((resource.RLIMIT_AS,512*1024**2),
                      (resource.RLIMIT_FSIZE,32*1024**2),(resource.RLIMIT_CPU,120)):
  soft,hard=resource.getrlimit(kind)
  cap=maximum if hard==resource.RLIM_INFINITY else min(maximum,hard)
  resource.setrlimit(kind,(cap,cap))
 available=sorted(os.sched_getaffinity(0))
 if not available: raise RuntimeError("no available CPU")
 os.sched_setaffinity(0,{available[0]})
 return {"AS":resource.getrlimit(resource.RLIMIT_AS),
         "FSIZE":resource.getrlimit(resource.RLIMIT_FSIZE),
         "CPU":resource.getrlimit(resource.RLIMIT_CPU),
         "affinity":sorted(os.sched_getaffinity(0)),
         "required_external_wall_seconds":180}

def prepare(args,state):
 began=time.monotonic(); policy=limits()
 root=args.input_root.resolve(strict=True)
 files={}; inputs={}
 for relative,(sha,size) in PINS.items():
  files[relative],inputs[relative]=pin(child(root,relative),sha,size)
 helper,helper_record=pin(args.intake_helper,args.expected_intake_helper_sha256)
 intake=args.intake_receipt.resolve(strict=True)
 intake_record=record(intake); evidence=json.loads(intake.read_text(encoding="utf-8"))
 if evidence.get("schema")!="p196.low9_clause_packet.proof_intake.v1" or \
    evidence.get("status")!="passed" or \
    evidence.get("helper_sha256")!=helper_record["sha256"]:
  raise ValueError("required helper-bound artifact intake has not passed")
 reports={}; report_files={}
 for name in ("physical","encoding"):
  report_files[name],reports[name]=report_binding(name,getattr(args,name+"_report"))
 own=Path(__file__).resolve(strict=True); own_record=record(own)
 normalizer=load_module("emit_zero_triple_clauses",files["providers/emit_zero_triple_clauses.py"])
 clock=load_module("emit_aligned_parity_clauses",files["providers/emit_aligned_parity_clauses.py"])
 provider=load_module("emit_low_nine_clauses",files["providers/emit_low_nine_clauses.py"])
 if provider.normalize_clause is not normalizer.normalize_clause or \
    provider.validate_rows is not normalizer.validate_rows or \
    provider.eligible_low_phases is not clock.eligible_low_phases or \
    provider.moving_at is not clock.moving_at:
  raise ValueError("unexpected provider imports")
 rows=json.loads(files["inputs/variables.json"].read_text(encoding="utf-8"))["rows"]
 normalizer.validate_rows(rows)
 if provider.TOTAL_RAW_INSTANCES!=EXPECTED_ROWS or provider.TOTAL_RAW_LITERALS!=EXPECTED_LITERALS:
  raise ValueError("provider cardinality contract")
 output=args.output.absolute(); output=output.parent.resolve(strict=True)/output.name
 if output.exists() or output.is_symlink() or output.name in ("",".",".."):
  raise FileExistsError(str(output))
 output.mkdir(); state["output"]=str(output)
 (output/"inputs").mkdir()
 for path in files.values(): shutil.copyfile(path,output/"inputs"/path.name)
 shutil.copyfile(own,output/"inputs"/"emit_standalone_low9.py")
 shutil.copyfile(helper,output/"inputs"/"verify_low9_artifact.py")
 shutil.copyfile(intake,output/"inputs"/"PROOF_INTAKE.json")
 for name,path in report_files.items():
  shutil.copyfile(path,output/"inputs"/(name+"_report.json"))
 manifest={
  "schema":"p196.low9.standalone.source_manifest.v1","emitter":own_record,
  "inputs":inputs,"proof_reports":reports,"proof_pairs":PROOFS,
  "artifact_intake_helper":helper_record,"artifact_intake_receipt":intake_record,
  "upstream_required_accepted_source_object_pairs":105,
  "upstream_artifact_id":17779459166,
  "upstream_artifact_sha256":"b9f6ff5118f026bcf56976dfcafb93f5d119ec92d4e206dc2d0d743bf52f42a2",
  "scope":"standalone necessary clause fragment; physical CNF absent",
  "native_solver_calls":0,"Lean_compiler_calls":0,"Lean_checker_calls":0}
 write_json(output/"source_manifest.json",manifest)
 unique=[]; indices={}; counts=collections.Counter(
     {"tautologies":0,"normalized_instances":0,"duplicate_instances":0})
 phases=collections.Counter(); raw_count=raw_literals=0
 with (output/"raw_instances.jsonl.gz").open("xb") as raw_file:
  with gzip.GzipFile(filename="",mode="wb",fileobj=raw_file,mtime=0,compresslevel=6) as stream:
   for instance in provider.instances(rows):
    if raw_count>=EXPECTED_ROWS: raise ValueError("extra raw instance")
    clause=instance["normalized_clause"]
    if clause is None:
     idx=None; counts["tautologies"]+=1
    else:
     if not isinstance(clause,tuple) or clause!=tuple(sorted(set(clause))) or any(
         type(x) is not int or not 1<abs(x)<=NVARS for x in clause):
      raise ValueError(("noncanonical clause",raw_count))
     counts["normalized_instances"]+=1
     if clause in indices:
      idx=indices[clause]; counts["duplicate_instances"]+=1
     else:
      idx=len(unique); indices[clause]=idx; unique.append(clause)
    if any(p[0]==228 for p in instance["positions"]):
     raise ValueError("auxiliary row228 was used")
    counts[instance["family"]]+=1
    counts["moving" if instance["moving"] else "stationary"]+=1
    counts["closing" if instance["phase"]==227 else "nonclosing"]+=1
    phases[instance["phase"]]+=1
    raw_literals+=len(instance["raw_literals"])
    row=dict(instance); row["instance_index"]=raw_count; row["unique_clause_index"]=idx
    stream.write((json.dumps(row,sort_keys=True,separators=(",",":"))+"\n").encode("ascii"))
    raw_count+=1
 if (raw_count,raw_literals)!=(EXPECTED_ROWS,EXPECTED_LITERALS):
  raise ValueError(("raw counts",raw_count,raw_literals))
 if (counts["low_nine_image"],counts["low_nine_pair"])!=(10260,17100):
  raise ValueError("family count")
 if (counts["moving"],counts["stationary"],counts["closing"])!=(4320,23040,240):
  raise ValueError("clock/move/closing count")
 if dict(phases)!={t:240 for t in range(1,228,2)}:
  raise ValueError("complete low-clock coverage")
 if counts["tautologies"]+counts["duplicate_instances"]+len(unique)!=EXPECTED_ROWS:
  raise ValueError("retention accounting")
 with (output/"clauses.cnf").open("xb") as f:
  for clause in unique: f.write(line(clause))
 with (output/"fragment.cnf.gz").open("xb") as raw_file:
  with gzip.GzipFile(filename="",mode="wb",fileobj=raw_file,mtime=0,compresslevel=6) as stream:
   stream.write(f"p cnf {NVARS} {len(unique)}\n".encode("ascii"))
   with (output/"clauses.cnf").open("rb") as f: shutil.copyfileobj(f,stream,1<<20)
 for name in ("raw_instances.jsonl.gz","fragment.cnf.gz"):
  with gzip.open(output/name,"rb") as f:
   while f.read(1<<20): pass
 for relative,(sha,size) in PINS.items(): pin(files[relative],sha,size)
 for name,path in report_files.items(): pin(path,PROOFS[name]["report"])
 for path,r in ((helper,helper_record),(intake,intake_record),(own,own_record)):
  pin(path,r["sha256"],r["bytes"])

 result={
  "schema":"p196.low9.standalone.fragment.result.v1",
  "status":"EMITTED_INDEPENDENT_ACTUAL_OUTPUT_AUDIT_REQUIRED",
  "scope":"standalone original-ID necessary clauses; not a complete model",
  "source_manifest_sha256":digest(output/"source_manifest.json"),
  "emitter_sha256":own_record["sha256"],
  "map_sha256":PINS["inputs/variables.json"][0],
  "provider_sha256":PINS["providers/emit_low_nine_clauses.py"][0],
  "clock_sha256":PINS["providers/emit_aligned_parity_clauses.py"][0],
  "normalizer_sha256":PINS["providers/emit_zero_triple_clauses.py"][0],
  "variables":NVARS,"fresh_variables":0,"raw_instances":raw_count,
  "raw_literals":raw_literals,"unique_clauses":len(unique),
  "unique_literals":sum(map(len,unique)),"counts":dict(counts),"phase_counts":dict(phases),
  "normalization":"1=true,-1=false; remove tautologies, signed sort/dedup",
  "deduplication":"exact normalized equality inside fragment, first occurrence order",
  "parent_CNF_loaded":False,"parent_deduplication_performed":False,
  "original_closing_row228_used":False,"old_residual_or_journal_imported":False,
  "native_solver_calls":0,"Lean_compiler_calls":0,"Lean_checker_calls":0,
  "P196_decided":False,"actual_limits":policy,"elapsed_seconds":time.monotonic()-began,
  "self_cpu_seconds":resource.getrusage(resource.RUSAGE_SELF).ru_utime+
                     resource.getrusage(resource.RUSAGE_SELF).ru_stime,
  "peak_self_rss_kib":resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
  "artifacts":{name:record(output/name) for name in
              ("raw_instances.jsonl.gz","clauses.cnf","fragment.cnf.gz","source_manifest.json")}}
 write_json(output/"result.json",result)
 files={str(p.relative_to(output)):record(p) for p in sorted(output.rglob("*")) if p.is_file()}
 write_json(output/"FILES.json",{"schema":"p196.low9.standalone.file_manifest.v1","files":files})
 print(json.dumps({
  "status":result["status"],"raw_instances":raw_count,"unique_clauses":len(unique),
  "counts":dict(counts),"result_sha256":digest(output/"result.json"),
  "fragment_sha256":digest(output/"fragment.cnf.gz"),
  "fragment_bytes":(output/"fragment.cnf.gz").stat().st_size,
  "files_manifest_sha256":digest(output/"FILES.json"),"native_solver_calls":0
 },sort_keys=True),flush=True)

if __name__=="__main__":
 parser=argparse.ArgumentParser()
 for name in ("input-root","intake-helper","intake-receipt",
              "physical-report","encoding-report","output"):
  parser.add_argument("--"+name,type=Path,required=True)
 parser.add_argument("--expected-intake-helper-sha256",required=True)
 args=parser.parse_args(); state={}
 try: prepare(args,state)
 except BaseException as error:
  if "output" in state:
   failure=Path(state["output"])/"failure.json"
   if not failure.exists():
    write_json(failure,{"status":"FAILED_NO_ACCEPTED_FRAGMENT",
     "error_type":type(error).__name__,"error":str(error)[:4000],"native_solver_calls":0})
  raise
