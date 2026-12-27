from pathlib import Path
import json,hashlib,difflib,ast
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636";P=O/"provider"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
path=P/"copy_original635_selected317.py";before=path.read_bytes()
assert pin(before)["sha256"]=="a4155b4e7feaab13439272b37bbd9bb4021ef95a24e8bea5d60efda842508071"
old='plan["paths"]["provider_work_children"]["original633"]'
new='plan["paths"]["provider_work_children"]["original634"]'
text=before.decode();assert text.count(old)==1;after=text.replace(old,new,1).encode()
h=O/"preparation/history/provider_draft_a4155";h.mkdir(parents=True,exist_ok=True)
for name,raw in [("copy_original635_selected317.py.txt",before),("source_delta.json",(P/"source_delta.json").read_bytes())]:
 q=h/name;assert not q.exists();q.write_bytes(raw)
path.write_bytes(after);ast.parse(after.decode())
base=(R/"native635_reconstructed/sealed_author/provider/copy_original634_selected313.py").read_bytes()
a=base.decode().splitlines(keepends=True);b=after.decode().splitlines(keepends=True);ops=[]
for tag,i,j,k,l in difflib.SequenceMatcher(a=a,b=b,autojunk=False).get_opcodes():
 if tag!="equal":ops.append({"old_start":i,"new_start":k,"before":"".join(a[i:j]),"after":"".join(b[k:l])})
f=a[:];v=b[:]
for x in reversed(ops):
 f[x["old_start"]:x["old_start"]+len(x["before"].splitlines(keepends=True))]=x["after"].splitlines(keepends=True)
 v[x["new_start"]:x["new_start"]+len(x["after"].splitlines(keepends=True))]=x["before"].splitlines(keepends=True)
assert "".join(f).encode()==after and "".join(v).encode()==base
delta={"schema":"p196-native636-provider-complete-exact-delta/v1","status":"UNEXECUTED_CURRENT_SOURCE","baseline":pin(base),"current":pin(after),"changes":ops,"whole_forward_exact":True,"whole_inverse_exact":True,"corrected_unexecuted_draft":{"identity":pin(before),"exact_old":old,"exact_new":new,"finding":"The predecessor plan stores the runtime provider under original634. The initial generated draft retained original633 in this one dictionary accessor; the corrected current accessor matches the pinned actual635 plan. Historical runtime suffix is unchanged.","subject_execution":False},"subject_import_or_execution":False}
(P/"source_delta.json").write_text(json.dumps(delta,indent=2)+"\n")
(h/"correction.json").write_text(json.dumps(delta["corrected_unexecuted_draft"],indent=2)+"\n")
print(json.dumps({"current":pin(after),"hunks":len(ops),"inverse":True,"subject_execution":False},indent=2))
