import ast, copy, hashlib, importlib.util, io, json, pathlib, stat, tarfile, tempfile, urllib.request, warnings, zipfile
R=pathlib.Path("/tmp/p196-global71/gate_draft"); S=R/"restore_imports.py"
ast.parse(S.read_bytes())
spec=importlib.util.spec_from_file_location("checked_restorer",S)
m=importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
http=[]
def blocked(*a,**k):
    http.append(True); raise AssertionError("network forbidden in data checks")
urllib.request.OpenerDirector.open=blocked
H=lambda b:hashlib.sha256(b).hexdigest()
checks=[]
def ok(n):checks.append(n)
def reject(n,fn):
    try:fn()
    except m.RestoreError:ok(n);return
    raise AssertionError("expected refusal: "+n)
def cache(c,b):
    p=c/"payloads"/H(b);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def zipbytes(entries):
    out=io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore",UserWarning)
        with zipfile.ZipFile(out,"w") as z:
            for n,b in entries:z.writestr(n,b)
    return out.getvalue()
with tempfile.TemporaryDirectory(prefix="p196-restorer-data-only-") as td:
    t=pathlib.Path(td);p=t/"packet";p.mkdir()
    a=pathlib.Path("/tmp/p196-global71/compatibility")
    cm=json.loads((a/"compatibility_inputs.json").read_bytes()); plan=(a/"compatibility-plan.json").read_bytes()
    pins={"files":{"compatibility-plan.json":H(plan)}}
    (p/"compatibility-plan.json").write_bytes(plan)
    m.validate_compatibility(p,pins,cm);ok("actual seven-module compatibility contract")
    wide=copy.deepcopy(cm);wide["native_scope"]["official_replay_modules"].append("P196.Other")
    reject("wider replay scope",lambda:m.validate_compatibility(p,pins,wide))
    empty=copy.deepcopy(cm);empty["selected_variants"]=[]
    reject("removed variant records",lambda:m.validate_compatibility(p,pins,empty))
    raw=json.dumps(cm).encode();(p/"compatibility_inputs.json").write_bytes(raw)
    pins["files"]["compatibility_inputs.json"]=H(raw);(p/"gate_pins.json").write_text(json.dumps(pins))
    reject("disabled compatibility before network",lambda:m.restore_compatibility_inputs(p,t/"unused",t/"objects0",t/"evidence0"))
    assert not (t/"unused").exists()
    src=b"import Std\n";obj=b"INERT TEST DATA, NOT A LEAN OBJECT\n"
    entry={"module":"P196.Fixture","source_sha256":H(src),"object_sha256":H(obj),"status":"INERT_DATA_TEST_ONLY"}
    rec=json.dumps({"modules":[entry]}).encode();arc=zipbytes([("source",src),("object",obj)])
    def mem(n,b):return {"kind":"archive_member","archive":"a","member":n,"sha256":H(b),"bytes":len(b)}
    gm={"schema":m.GLOBAL_SCHEMA,"enabled":True,"pending_roots":[],"context_conflicts":[],"project_prefixes":["P196."],"standard_imports":["Std"],"accepted_roots":["P196.Fixture"],
      "providers":{"a":{"kind":"artifact","artifact_id":1,"format":"zip","sha256":H(arc),"bytes":len(arc)}},
      "records":[{"id":H(rec),"kind":"repository_file","commit":"1"*40,"path":"test.json","sha256":H(rec),"bytes":len(rec)}],
      "imports":[{"module":"P196.Fixture","imports":["Std"],"source":mem("source",src),"object":mem("object",obj),"original_acceptance":{"record_sha256":H(rec),"record_module_entry":entry}}]}
    def put(v):
        b=json.dumps(v).encode();(p/"accepted_imports.json").write_bytes(b)
        (p/"gate_pins.json").write_text(json.dumps({"files":{"accepted_imports.json":H(b)},"closure":{"file":"accepted_imports.json","sha256":H(b),"expected_import_count":1}}))
    for label,change in [("disabled global",lambda x:x.update(enabled=False)),("missing conflicts",lambda x:x.pop("context_conflicts")),("nonempty conflicts",lambda x:x.update(context_conflicts=[1])),("pending producers",lambda x:x.update(pending_roots=["P196.Pending"]))]:
        v=copy.deepcopy(gm);change(v);put(v)
        reject(label,lambda:m.restore_accepted_imports(p,t/"unused",t/"objects0",t/"evidence0"))
    assert not (t/"unused").exists()
    c=t/"cache";cache(c,arc);cache(c,rec);put(gm)
    snap=m.restore_accepted_imports(p,c,t/"objects",t/"evidence")
    assert snap=={"P196/Fixture.olean":H(obj)} and m.verify_unchanged(t/"objects",snap)
    intake=json.loads((t/"evidence/intake.json").read_bytes())
    assert intake["status"]=="passed" and intake["context_conflicts"]==[]
    assert intake["modules"][0]["source_path"]==str(t/"evidence/P196/Fixture.lean")
    assert intake["modules"][0]["object_path"]==str(t/"objects/P196/Fixture.olean")
    assert (t/"evidence/original-records"/(H(rec)+".json")).read_bytes()==rec
    ok("inert end-to-end restore and exact receipt bytes")
    f=t/"objects/P196/Fixture.olean";f.chmod(0o644);f.write_bytes(b"changed");f.chmod(0o444)
    reject("changed object hash",lambda:m.verify_unchanged(t/"objects",snap))
    def case(label,raw,name,expected,rejected=True,fmt="zip"):
        c=t/("case"+str(len(checks)));c.mkdir();cache(c,raw)
        r=m.Resolver({"providers":{"a":{"kind":"artifact","artifact_id":2,"sha256":H(raw),"bytes":len(raw),"format":fmt}}},c)
        v={"kind":"archive_member","archive":"a","member":name,"sha256":H(expected),"bytes":len(expected)}
        try:
            if rejected:reject(label,lambda:r.materialize(v))
            else:assert r.materialize(v).read_bytes()==expected;ok(label)
        finally:r.close()
    case("duplicate member",zipbytes([("x",b"a"),("x",b"a")]),"x",b"a")
    case("normalized alias duplicate",zipbytes([("x",b"a"),("./x",b"a")]),"x",b"a")
    link=zipfile.ZipInfo("x");link.create_system=3;link.external_attr=(stat.S_IFLNK|0o777)<<16
    case("symlink member",zipbytes([(link,b"target")]),"x",b"target")
    case("wrong member hash",zipbytes([("x",b"wrong")]),"x",b"right")
    case("traversing path",zipbytes([("../x",b"a")]),"../x",b"a")
    out=io.BytesIO()
    with tarfile.open(fileobj=out,mode="w:gz") as tf:
        info=tarfile.TarInfo("x");info.size=1;tf.addfile(info,io.BytesIO(b"a"))
    case("regular tar member",out.getvalue(),"x",b"a",False,"tar.gz")
    inner=zipbytes([("x",b"nested")]);outer=zipbytes([("inner.zip",inner)])
    c=t/"nested";c.mkdir();cache(c,outer)
    providers={"outer":{"kind":"artifact","artifact_id":3,"sha256":H(outer),"bytes":len(outer),"format":"zip"},"inner":{"kind":"nested_archive","archive":"outer","member":"inner.zip","sha256":H(inner),"bytes":len(inner),"format":"zip"}}
    r=m.Resolver({"providers":providers},c)
    try:
        assert r.materialize({"kind":"archive_member","archive":"inner","member":"x","sha256":H(b"nested"),"bytes":6}).read_bytes()==b"nested"
        ok("explicit nested archive")
    finally:r.close()
    req=urllib.request.Request("https://api.github.com/example",headers={"Authorization":"Bearer TEST_ONLY"})
    rr=m.SafeRedirect().redirect_request(req,None,302,"",{},"https://downloads.example/fixture")
    assert rr.get_header("Authorization") is None;ok("authorization stripped on redirect")
assert not http
result={"status":"DATA_ONLY_CHECKS_PASSED","checks":checks,"http_calls":0,"lean_or_checker_processes":0,"helper_sha256":H(S.read_bytes()),"fixture_scope":"Inert temporary bytes only; no Lean proof acceptance asserted."}
(R/"restore_imports_data_checks.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result))
