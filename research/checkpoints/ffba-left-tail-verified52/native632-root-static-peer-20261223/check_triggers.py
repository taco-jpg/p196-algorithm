import json, pathlib, hashlib, yaml
root=pathlib.Path(__file__).parent
branch="ci/ffba-two-late-zero-repair632-20261223"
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
    rows.append({"path":w["path"],"branches":branches,"native632_triggered":matched,
                 "sha":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
                 "bytes":len(raw)})
assert len(rows)==64 and not any(r["native632_triggered"] for r in rows)
out={"schema":"p196-native632-root-live-trigger-check/v1","base":"0a5fcaf3cc16fe04a7c3813cccda0d068c2caf09","status":"PASS","count":64,"branch":branch,"workflows":rows}
(root/"trigger_check.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":"PASS","workflows":64,"matched":0}))
