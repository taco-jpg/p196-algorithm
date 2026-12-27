from pathlib import Path
import hashlib,json,re,difflib,ast
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");B=R/"native635_reconstructed/sealed_author";O=R/"native636";C=O/"controls"
def pin(raw):return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def emit(rel,raw):
 if isinstance(raw,str):raw=raw.encode()
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==raw,rel
 else:p.write_bytes(raw)
 return pin(raw)
def diff(old,new):
 a=old.splitlines(keepends=True);b=new.splitlines(keepends=True);out=[]
 for tag,i,j,k,l in difflib.SequenceMatcher(a=a,b=b,autojunk=False).get_opcodes():
  if tag!="equal":out.append({"old_start":i,"new_start":k,"before":"".join(a[i:j]),"after":"".join(b[k:l])})
 f=a[:];v=b[:]
 for x in reversed(out):
  f[x["old_start"]:x["old_start"]+len(x["before"].splitlines(keepends=True))]=x["after"].splitlines(keepends=True)
  v[x["new_start"]:x["new_start"]+len(x["after"].splitlines(keepends=True))]=x["before"].splitlines(keepends=True)
 assert "".join(f)==new and "".join(v)==old
 return out
ph=pin((C/"target_plan.json").read_bytes())["sha256"];ch=pin((C/"core652.json").read_bytes())["sha256"]
common={"e21e8afdbff6244a8c045e60f028708c8aa9f113ac1d79e4c045deec1e2c3ce9":ph,"5a5dfd9503a3fd696da49fca9da1d26f4be78c53485dbb015a9a4225c42707f4":ch,"native635":"native636","original634":"original635","Original634":"Original635","ORIGINAL634":"ORIGINAL635","copy634":"copy635","17944036992":"17947780056"}
hm={"all313_and5":"all317_and1","all313_provider":"all317_provider","SELECTED313":"SELECTED317","selected313":"selected317","Selected313":"Selected317","run5":"run1","Exact5 targets and30 audits required":"Exact1 target and8 audits required","exact5-target":"exact1-target","Incomplete5-target":"Incomplete1-target","PASS_5_NEW_TARGET":"PASS_1_NEW_TARGET","len(targets) == 5":"len(targets) == 1",'len({t["module"] for t in targets}) == 5':'len({t["module"] for t in targets}) == 1','"new_target_count": 5':'"new_target_count": 1','report["builder_call_attempts"] == 5':'report["builder_call_attempts"] == 1',"== 30":"== 8",'"expected_audit_count": 30':'"expected_audit_count": 8',"227523964":"230679447"}
records={}
for name in ["run_new_targets.py","restore_runtime36.py"]:
 old=(B/"controls"/name).read_text();repls=dict(common)
 if name=="run_new_targets.py":repls.update(hm)
 nums={"648":"652","313":"317","626":"634"}
 pattern="|".join([re.escape(k) for k in sorted(repls,key=len,reverse=True)]+[r"(?<![A-Za-z0-9_])"+k+r"(?![A-Za-z0-9_])" for k in nums])
 counts={}
 def sub(m):
  k=m.group();counts[k]=counts.get(k,0)+1
  return repls[k] if k in repls else nums[k]
 current=re.sub(pattern,sub,old);ast.parse(current)
 emit("controls/"+name,current)
 records[name]={"baseline":pin(old.encode()),"current":pin(current.encode()),"changes":diff(old,current),"whole_forward_exact":True,"whole_inverse_exact":True,"simultaneous_context_replacements":counts,"subject_import_or_execution":False}
emit("preparation/executable_delta_partial.json",json.dumps({"schema":"p196-native636-complete-executable-delta/v1","status":"WORKFLOW_MANIFEST_BINDING_PENDING","records":records,"all_native_resources_literal":True,"subjects_executed":False},indent=2)+"\n")
print(json.dumps({k:{"pin":v["current"],"hunks":len(v["changes"])} for k,v in records.items()},indent=2))
