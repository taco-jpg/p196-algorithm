import json, pathlib, hashlib, yaml
root=pathlib.Path(__file__).parent
branch="ci/ffba-phase42-preimages-repair634-20261223"
workflows=json.loads((root/"actual_base_workflow_texts.json").read_text())
rows=[]
for w in workflows:
    doc=yaml.safe_load(w["text"])
    event=doc.get("on",doc.get(True))
    if isinstance(event,dict) and "push" in event:
        push=event["push"]
        assert isinstance(push,dict) and isinstance(push.get("branches"),list),w["path"]
        branches=push["branches"]
        assert all(isinstance(s,str) and not any(x in s for x in "*?![") for s in branches),w["path"]
        matched=branch in branches
    else:
        assert not isinstance(event,str) or event!="push"
        assert not isinstance(event,list) or "push" not in event
        branches=[]
        matched=False
    raw=w["text"].encode()
    rows.append({"path":w["path"],"branches":branches,"native634_triggered":matched,
                 "sha":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
                 "bytes":len(raw)})
assert len(rows)==66 and not any(r["native634_triggered"] for r in rows)
out={"schema":"p196-native634-root-live-trigger-check/v1","base":"1094d26a54f9fa650ec6b1413d8babaf385e964c","status":"PASS","count":66,"branch":branch,"workflows":rows}
(root/"trigger_check.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":"PASS","workflows":66,"matched":0}))
