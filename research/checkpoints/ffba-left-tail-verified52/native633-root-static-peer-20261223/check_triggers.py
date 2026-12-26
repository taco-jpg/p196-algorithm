import json, pathlib, hashlib, yaml
root=pathlib.Path(__file__).parent
branch="ci/ffba-phase40-sources-repair633-20261223"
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
    rows.append({"path":w["path"],"branches":branches,"native633_triggered":matched,
                 "sha":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
                 "bytes":len(raw)})
assert len(rows)==65 and not any(r["native633_triggered"] for r in rows)
out={"schema":"p196-native633-root-live-trigger-check/v1","base":"1417e38ee6c77dfac50ddfdcac0d2ff0fccda7d0","status":"PASS","count":65,"branch":branch,"workflows":rows}
(root/"trigger_check.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":"PASS","workflows":65,"matched":0}))
