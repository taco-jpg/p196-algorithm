from pathlib import Path
import json,hashlib,shutil
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def old_leaf_evidence(c,api,out=None,payload=None):
    rows=[]
    for s in c["accepted_local_pairs"]:
        r=Path(s["root"]);vpath=r/"VERIFIED.json";rp=r/s["paired"];ap=r/s["audit"]
        assert sha(vpath)==s["registry_sha256"] and sha(rp)==s["paired_sha256"] and sha(ap)==s["audit_sha256"]
        v=json.loads(vpath.read_text());pair=json.loads(rp.read_text());audit=json.loads(ap.read_text())
        name=s["module"];b=c["modules"][name]
        assert v["module"]==name and audit["exit_code"]==0
        assert v["source_sha256"]==b["source_sha256"] and v["object_sha256"]==b["object_sha256"]
        assert [a["action"] for a in pair]==["build","replay"]
        for a in pair:
            assert a["status"]=="PASS" and a["exit_code"]==0 and a["source_unchanged"]
            assert a["source_sha256"]==b["source_sha256"] and a["olean_sha256"]==b["object_sha256"]
        assert audit["object_sha256"]==b["object_sha256"]
        names=v.get("endpoint_names",v.get("endpoints"))
        log=audit["log"];lp=Path(log["path"] if isinstance(log,dict) else log)
        lh=log["sha256"] if isinstance(log,dict) else audit["log_sha256"]
        assert sha(lp)==lh and api["audit_axioms"](lp.read_text(),names)==v["axioms"]
        files=[vpath,rp,ap,lp]
        if "dependencies" in s:
            dp=r/s["dependencies"];assert sha(dp)==s["dependencies_sha256"]
            deps=json.loads(dp.read_text())["modules"];assert len(deps)==74
            for n,d in deps.items():
                for key in ["source_sha256","object_sha256","imports"]:assert c["modules"][n][key]==d[key]
            files.append(dp)
        if out is not None:
            dest=out/"accepted_evidence"/name;dest.mkdir(parents=True,exist_ok=False)
            for p in files:shutil.copyfile(p,dest/p.name)
        for kind,rel in [("source",s["source"]),("object",s["object"])]:
            p=r/rel;assert sha(p)==b[kind+"_sha256"] and p.stat().st_size==c["files"][b[kind]]["bytes"]
            if payload is not None:
                dest=payload/b[kind];assert not dest.exists()
                dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,dest);dest.chmod(0o444)
        rows.append({"module":name,"raw_evidence":{p.name:sha(p) for p in files},"source_sha256":b["source_sha256"],"object_sha256":b["object_sha256"],"new_compile_or_replay":False})
    return rows
