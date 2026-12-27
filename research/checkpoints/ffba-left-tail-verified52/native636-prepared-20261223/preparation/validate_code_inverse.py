from pathlib import Path
import hashlib,json,ast
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636";B=R/"native635_reconstructed/sealed_author";C=O/"controls";P=O/"provider"
rows=[]
def ck(n,v):rows.append({"id":n,"pass":bool(v)})
def load(p):return json.loads(Path(p).read_bytes())
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def functions(text):return {n.name:ast.get_source_segment(text,n) for n in ast.parse(text).body if isinstance(n,ast.FunctionDef)}
def run():
 d=load(O/"preparation/execution_delta.json")
 paths={"run_new_targets.py":(B/"controls/run_new_targets.py",C/"run_new_targets.py"),"restore_runtime36.py":(B/"controls/restore_runtime36.py",C/"restore_runtime36.py"),"workflow.template.yml.txt":(B/"controls/workflow.template.yml.txt",C/"workflow.template.yml.txt"),"copy_original635_selected317.py":(B/"provider/copy_original634_selected313.py",P/"copy_original635_selected317.py")}
 for name,(bp,np) in paths.items():
  old=bp.read_text();new=np.read_text();r=d["records"][name]
  ck("old pin "+name,pin(old.encode())==r["baseline"]);ck("new pin "+name,pin(new.encode())==r["current"])
  a=old.splitlines(keepends=True);b=new.splitlines(keepends=True)
  for i,x in enumerate(reversed(r["changes"])):
   n=len(x["before"].splitlines(keepends=True));m=len(x["after"].splitlines(keepends=True))
   ck("old exact delta context "+name+str(i),"".join(a[x["old_start"]:x["old_start"]+n])==x["before"])
   ck("new exact delta context "+name+str(i),"".join(b[x["new_start"]:x["new_start"]+m])==x["after"])
   a[x["old_start"]:x["old_start"]+n]=x["after"].splitlines(keepends=True)
   b[x["new_start"]:x["new_start"]+m]=x["before"].splitlines(keepends=True)
  ck("full forward "+name,"".join(a)==new);ck("full inverse "+name,"".join(b)==old)
  if name.endswith(".py"):ast.parse(new);ck("AST only "+name,True)
 provider=(P/"copy_original635_selected317.py").read_text();harness=(C/"run_new_targets.py").read_text();runtime=(C/"restore_runtime36.py").read_text()
 for label,names,bp,now,total in [
  ("provider",["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"],B/"provider/copy_original634_selected313.py",provider,12),
  ("harness",["require","sha","canonical","read_json","write","copy_new","inspect_pairs","memory_available","tools_unchanged","original_receipt","verify_success","inspect_sources","inspect_completed"],B/"controls/run_new_targets.py",harness,17),
  ("runtime",["require","sha","canonical","safe_error","write"],B/"controls/restore_runtime36.py",runtime,7)]:
  oldf=functions(bp.read_text());newf=functions(now);ck("function count "+label,len(newf)==total)
  for fn in names:ck("literal function "+label+"/"+fn,oldf[fn]==newf[fn])
 for name in ["trusted_build.py","install_runtime36.py","validate_static.py","action_pins.json","historical_inventory_downloader.py"]:
  ck("literal unchanged control "+name,(C/name).read_bytes()==(B/"controls"/name).read_bytes())
  if name.endswith(".py"):ast.parse((C/name).read_text());ck("unchanged AST only "+name,True)
 ck("literal provider downloader",(P/"historical_inventory_downloader.py").read_bytes()==(B/"provider/historical_inventory_downloader.py").read_bytes())
 ck("resource dictionary literal",load(C/"target_plan.json")["resources"]==load(B/"controls/target_plan.json")["resources"])
error=None
try:run()
except Exception as e:error={"type":type(e).__name__,"message":str(e)};ck("adapter completed",False)
result={"schema":"p196-native636-author-exact-code-inverses/v1","status":"PASS" if all(x["pass"] for x in rows) and error is None else "FAIL","checks":rows,"check_count":len(rows),"error":error,"subject_imports":0,"subject_execution":0}
p=O/"preparation/validation/code_inverse_checks.json";p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"checks":len(rows),"failures":[r for r in rows if not r["pass"]],"error":error}))
raise SystemExit(0 if result["status"]=="PASS" else 1)
