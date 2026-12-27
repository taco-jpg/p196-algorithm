import json,pathlib,hashlib,yaml
R=pathlib.Path("/workspace/scratch/ffba608bf883/ffba_recovery91")
O=R/"native636_root_gate"
O.mkdir(exist_ok=True)
branch="ci/ffba-five-exclusion-repair636-20261223"
base=json.loads((R/"root108_checkpoint/native635/base67_workflows.json").read_bytes())
old=(R/"root109_checkpoint/native635/executed_workflow.yml.txt").read_text()
base.append({"path":".github/workflows/ffba-five-ten-sources-native635.yml","sha":"4edc0e13fef9270938ccdf6a38f31f782aef79fd","bytes":4731,"text":old})
current=(R/"native636/controls/workflow.template.yml.txt").read_text()
new={"path":".github/workflows/ffba-five-exclusion-native636.yml","text":current}
actual=json.loads((R/"native636/controls/inherited68_workflow_inventory.json").read_bytes())
actual_by_path={x["path"]:x for x in actual}
assert len(base)==len(actual_by_path)==68
rows=[]
for item in base+[new]:
 raw=item["text"].encode()
 digest=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
 if item in base:
  a=actual_by_path[item["path"]]
  assert digest==item["sha"]==a["sha"] and len(raw)==item["bytes"]==a["size"],item["path"]
 doc=yaml.safe_load(item["text"]);event=doc.get("on",doc.get(True));branches=[]
 if isinstance(event,dict) and "push" in event:
  push=event["push"]
  assert isinstance(push,dict) and isinstance(push.get("branches"),list),item["path"]
  branches=push["branches"]
  assert all(isinstance(x,str) and not any(c in x for c in "*?![") for x in branches),item["path"]
 else:
  assert not isinstance(event,str) or event!="push"
  assert not isinstance(event,list) or "push" not in event
 rows.append({"path":item["path"],"git_blob":digest,"bytes":len(raw),"branches":branches,"matches":branch in branches})
assert [r["path"] for r in rows if r["matches"]]==[new["path"]]
out={"schema":"p196-native636-root-prospective-trigger-check/v1","status":"PASS_PROSPECTIVE_TEMPLATE_ONLY","base":"9df3bf616add0d8539184959d627095923b93bb9","base_count":68,"prospective_count":69,"branch":branch,"rows":rows,"candidate_observed":False,"ref_action":False}
(O/"trigger_check.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":out["status"],"base":68,"prospective":69,"matching":1}))
