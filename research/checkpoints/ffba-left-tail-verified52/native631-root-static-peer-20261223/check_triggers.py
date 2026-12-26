import json, pathlib, hashlib, yaml
root=pathlib.Path(__file__).parent
branch="ci/ffba-two-zero-following-repair631-20261223"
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
    rows.append({"path":w["path"],"branches":branches,"native631_triggered":matched,
                 "sha":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
                 "bytes":len(raw)})
assert len(rows)==63 and not any(r["native631_triggered"] for r in rows)
out={"schema":"p196-native631-root-live-trigger-check/v1","base":"4f63fe36f617404d5f5a03d9a2604026bf37861e","status":"PASS","count":63,"branch":branch,"workflows":rows}
(root/"trigger_check.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps({"status":"PASS","workflows":63,"matched":0}))
