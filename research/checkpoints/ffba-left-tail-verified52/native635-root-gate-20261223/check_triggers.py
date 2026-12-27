import json,pathlib,hashlib,yaml
root=pathlib.Path(__file__).parent
branch="ci/ffba-five-ten-sources-repair635-20261223"
base=json.loads((root/"base67_workflows.json").read_text())
new=json.loads((root/"current_workflow.json").read_text())
assert len(base)==67
rows=[]
for item in base+[new]:
    raw=item["text"].encode()
    digest=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
    if item in base:
        assert digest==item["sha"] and len(raw)==item["bytes"],item["path"]
    doc=yaml.safe_load(item["text"])
    event=doc.get("on",doc.get(True))
    branches=[]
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
out={"status":"PASS_PROSPECTIVE_TEMPLATE_ONLY","base":"35140bf2cf784c4ca07e205987eef18fd2f9aa16","base_count":67,"prospective_count":68,"branch":branch,"rows":rows,"candidate_observed":False,"ref_action":False}
(root/"trigger_check.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":out["status"],"base":67,"prospective":68,"matching":1}))
