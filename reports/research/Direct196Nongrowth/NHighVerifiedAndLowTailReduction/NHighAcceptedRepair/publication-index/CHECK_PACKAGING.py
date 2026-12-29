import hashlib, json, pathlib, sys
inp=pathlib.Path(sys.argv[1])
out=pathlib.Path(sys.argv[2])
x=json.loads(inp.read_text())
checks=[]
seen=set()
for e in x["entries"]:
    name=e["name"]
    p=pathlib.PurePosixPath(name)
    safe=(not p.is_absolute() and ".." not in p.parts and name not in seen)
    seen.add(name)
    b=pathlib.Path(e["local_path"]).read_bytes()
    actual={"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
        "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
    ok=safe and all(actual[k]==e[k] for k in actual)
    checks.append({"name":name,"PASS":ok,"actual":actual})
report={"schema":"support388-N1122-repair-publication-packaging-report-v1",
    "status":"PASS" if all(c["PASS"] for c in checks) else "FAIL",
    "member_count":len(checks),"checks":checks,
    "remote_reads_repeated":0,"encoding_repeated":0,"native_executions":0,
    "source_or_theorem_checks":0,"scope":x["scope"]}
out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":report["status"],"members":len(checks)}))
sys.exit(0 if report["status"]=="PASS" else 1)
