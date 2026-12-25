#!/usr/bin/env python3
"""Verify pinned Completion38 data before runtime or proof execution."""
import argparse,ast,hashlib,json,re,textwrap
from pathlib import Path
def digest(raw): return hashlib.sha256(raw).hexdigest()
def require(ok,msg):
    if not ok: raise ValueError(msg)
def safe(root,name):
    p=Path(name);require(not p.is_absolute() and p.parts and all(x not in (".","..") for x in p.parts),"Unsafe path")
    q=root
    for part in p.parts:
        q=q/part;require(not q.is_symlink(),"Symlink input")
    require(q.is_file() and q.resolve().is_relative_to(root),"Nonregular/outside input")
    return q
def function_text(s,name):
    m=re.search(r"^def "+re.escape(name)+r"\(",s,re.M);require(m is not None,"Missing function")
    n=re.search(r"\n(?:def |if __name__)",s[m.start()+1:])
    return s[m.start():] if n is None else s[m.start():m.start()+1+n.start()]
def main():
    p=argparse.ArgumentParser()
    for k in ["checkout","output","control-sha256","packet"]:p.add_argument("--"+k,required=True)
    a=p.parse_args();root=Path(a.checkout).resolve();packet=safe(root,a.packet+"/control_manifest.json").parent
    out=Path(a.output);require(not out.exists(),"No restart");out.parent.mkdir(parents=True,exist_ok=True)
    r={"schema":"p196-completion38-static-validation/v1","status":"INCOMPLETE","checks":0,"compiler_calls":0,"checker_calls":0,"runtime_executions":0,"accepted_object_reads":0,"artifact_downloads":0,"intake_calls":0,"p196_decided":False}
    def save():out.write_text(json.dumps(r,sort_keys=True,indent=2)+"\n")
    def check(ok,msg):require(ok,msg);r["checks"]+=1
    save()
    try:
        raw=(packet/"control_manifest.json").read_bytes();check(digest(raw)==a.control_sha256,"Control hash");c=json.loads(raw)
        check(c["accepted_pairs"]==509 and c["new_modules"]==41 and c["new_endpoint_audits"]==97,"Scope")
        check(c["accepted_source_compilations_in_new_gate"]==c["accepted_object_replays"]==0,"Gate accounting")
        check(c["separate_recovery_accepted_source_compilations"]==3 and c["recovery_adds_acceptance"] is False,"Recovery accounting")
        check(len(c["files"])==len({x["path"] for x in c["files"]}),"Duplicate pin")
        for x in c["files"]:
            f=safe(root,x["path"]);b=f.read_bytes();check(len(b)==x["bytes"] and digest(b)==x["sha256"],"Input "+x["path"])
            if f.suffix==".py":ast.parse(b,filename=str(f));r["checks"]+=1
        source=Path(c["source_prefix"])
        m=json.loads(safe(root,str(source/"manifest.json")).read_bytes())
        registry=json.loads(safe(root,str(source/"registry.json")).read_bytes())["Completion38"]
        raw=safe(root,str(source/"lineage/accepted509_core.json")).read_bytes()
        check(digest(raw)=="dc2715645720d2d9190ddb522d495cc0bafba41105d46e501aa3efd40f5a7730","Core hash")
        core=json.loads(raw);accepted=core["pairs"];byname={x["module"]:x for x in accepted};names=set(byname)
        check(len(accepted)==len(names)==509 and core["individual_passes"]==3 and core["individual_endpoint_audits"]==6,"Acceptance scope")
        check(core["whole_original_gate_passed"] is False,"Failed original retained")
        targets=m["targets"];endpoints=[]
        check(len(targets)==41 and m["endpoint_audit_count"]==97 and m["accepted_count"]==509,"Source scope")
        for x in targets:
            name=x["module"];b=safe(root,str(source/x["source_path"])).read_bytes()
            check(name not in names and x["target_source_path"]==name.replace(".","/")+".lean","Canonical target")
            check(digest(b)==x["source_sha256"] and len(b)==x["source_utf8_bytes"],"Source pin")
            imports=re.findall(r"^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$",b.decode(),re.M)
            check(imports==x["imports"],"Imports")
            check(all(not d.startswith("P196.") or d in names for d in imports),"Import order")
            names.add(name);endpoints.extend(x["endpoints"])
        check(len(endpoints)==len(set(endpoints))==97,"Endpoint scope")
        check(registry["modules"]==[x["module"] for x in targets] and registry["endpoints"]==endpoints,"Registry order")
        check(registry["endpoint_modules"]=={e:x["module"] for x in targets for e in x["endpoints"]},"Endpoint owners")
        direct=m["accepted_direct_dependencies"]
        check(len(direct)==16 and {x["module"] for x in direct}=={d for x in targets for d in x["imports"] if d in byname},"Direct imports")
        for x in direct:check(all(x[k]==byname[x["module"]][k] for k in ["module","source_sha256","object_sha256","imports"]),"Accepted tuple")
        statements=json.loads(safe(root,str(source/"endpoint_statements.json")).read_bytes())
        check([x["name"] for x in statements]==endpoints,"Statement order")
        bodies={x["module"]:safe(root,str(source/x["source_path"])).read_text() for x in targets}
        for x in statements:check(digest(x["header"].encode())==x["header_sha256"] and x["header"] in bodies[x["module"]],"Full header")
        wf=safe(root,".github/workflows/ffba-completion38.yml").read_text()
        blocks=re.findall(r"(?ms)^          python3 - <<'PY'\n(.*?)^          PY$",wf)
        check(len(blocks)==4,"Workflow Python block count")
        for block in blocks:ast.parse(textwrap.dedent(block));r["checks"]+=1
        check("continue-on-error" not in wf and wf.count("if: always()")==2,"Failure preservation")
        check("      - research/ffba-completion38-20261224\n" in wf,"Isolated branch trigger")
        runner=(packet/"completion38_runner.py").read_text()
        for name in ["read_plan","gate_targets","main"]:
            before=(packet/"baseline"/(name+".py.txt")).read_text()
            check(function_text(runner,name).rstrip()==before.rstrip(),"Protected function "+name)
        definitions={x.name for x in ast.parse(runner).body if isinstance(x,(ast.FunctionDef,ast.AsyncFunctionDef))}
        check(definitions=={"load_intake","reviews","target_rows","plan_binding","prepare","read_plan","gate_targets","main"},"Function set")
        check("helpers = intake_adapter.helpers" in runner and "original = helpers.original" in runner,"Helper aliases")
        check("ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 509,41,97" in runner,"Controller scope")
        r.update(status="PASS_PINNED_SOURCE_CONTROLLER_DATA_ONLY",source_modules=41,endpoint_audits=97,control_sha256=a.control_sha256)
        save();print(json.dumps(r),flush=True)
    except BaseException as exc:
        r.update(status="FAILED_BEFORE_PROOF",error_class=type(exc).__name__,error=str(exc)[:1000]);save();raise
if __name__=="__main__":main()
