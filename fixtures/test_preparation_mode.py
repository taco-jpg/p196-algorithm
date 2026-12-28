"""Finite SOURCE fixtures; actual execution is pending. No Git, network, worker or native call."""
import argparse, ast, copy, hashlib, json, re, sys, tempfile, types, unittest
import contextlib, io, os, stat
from unittest import mock
from pathlib import Path, PurePosixPath
PINS = {"bootstrap":"1531bdf2d043a2aee8ed2d5451254886059a008a35e8953d32edaa6447433da0",
        "prior":"1d0256475cd0fbbbacf3bd35b4a49dc01ff24a3e71606b11a2c4f2d75291ec66",
        "workflow":"0ee3f227aa2366615748be9087023aa98c88928cafae994747b92cab1745e853"}
CANDIDATE={"commit":"a886cb099292dc689e0be391034f7849097bd061","tree":"1f55a392b1bd3039f04e93c9aa67a096960621c9"}
WORKER={"bytes":16805,"sha256":"fd358b7f079330b935c173ce0371a04e362048260f9a885383ca9d2d474c578f","git_blob":"2654c1e2c3a8e951844e6ca91a78dd363c58096f"}
ARGS=None
def need(ok,message):
    if not ok: raise ValueError(message)
def encoded(v): return (json.dumps(v,sort_keys=True,indent=2)+"\n").encode()
def pin(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def descriptor(v):
    need(isinstance(v,dict) and type(v.get("bytes")) is int and v["bytes"]>0 and re.fullmatch("[0-9a-f]{40}",v.get("git_blob","")) and re.fullmatch("[0-9a-f]{64}",v.get("sha256","")),"Fixture descriptor")
    return v
def fn(tree,name,scope):
    nodes=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name==name]
    need(len(nodes)==1,"Exact function selector")
    exec(compile(ast.Module(body=nodes,type_ignores=[]),"<exact-source-function>","exec"),scope)
    return scope[name]
def has_action(node,root):
    for n in ast.walk(node):
        if isinstance(n,ast.Subscript) and isinstance(n.value,ast.Name) and n.value.id==root and isinstance(n.slice,ast.Constant) and n.slice.value=="action": return True
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id==root and n.func.attr=="get" and n.args and isinstance(n.args[0],ast.Constant) and n.args[0].value=="action": return True
    return False
def guard(body,root):
    nodes=[n for n in body if isinstance(n,ast.Expr) and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name) and n.value.func.id=="need" and has_action(n,root)]
    need(len(nodes)==1,"Actual action guard")
    return compile(ast.Module(body=nodes,type_ignores=[]),"<actual-guard>","exec")
class PreparationModeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw={}
        for key,path in (("bootstrap",ARGS.bootstrap),("prior",ARGS.prior_bootstrap),("workflow",ARGS.workflow)):
            raw=Path(path).read_bytes()
            need(len(raw)<=128*1024 and hashlib.sha256(raw).hexdigest()==PINS[key],"Exact source")
            cls.raw[key]=raw
        cls.tree=ast.parse(cls.raw["bootstrap"]); cls.prior=ast.parse(cls.raw["prior"])
    def activation(self,tree,v):
        raw=encoded(v)
        scope={"Path":Path,"re":re,"hashlib":hashlib,"need":need,"descriptor":descriptor,
               "read":lambda p:raw,"parse":json.loads,"CANDIDATE":CANDIDATE,"DATA_PIN":pin(b"DATA"),
               "WORKER_REVIEW":pin(b"review"),"ASSEMBLY_FENCE":23,"TRANSPORT_FENCE":25}
        return fn(tree,"activation",scope)(types.SimpleNamespace(activation="fixture",activation_sha256=hashlib.sha256(raw).hexdigest()))
    def value(self,action="prepare-unapplied-map"):
        slot="1"*32
        return {"schema":"p196.union-accounting.hosted-activation.v1","candidate":CANDIDATE,"data_manifest":pin(b"DATA"),"slot":slot,"action":action,"custody_ref":"refs/heads/p196-custody/union-accounting-"+slot,"owner":{"executor":"301","fence":23,"transport_fence":25,"publication_owner":"fixture"},"execution_authority":pin(b"grant"),"input_review":pin(b"input"),"bootstrap_source_review":pin(b"source")}
    def test_01_exact_current_and_retained_prior_actions(self):
        self.assertEqual(self.activation(self.tree,self.value())[1]["action"],"prepare-unapplied-map")
        self.assertEqual(self.activation(self.prior,self.value("account-and-render"))[1]["action"],"account-and-render")
        for tree,action in ((self.tree,"account-and-render"),(self.prior,"prepare-unapplied-map"),(self.tree,None),(self.tree,"prepare")):
            with self.assertRaises(ValueError): self.activation(tree,self.value(action))
    def test_02_candidate_data_slot_and_fences_stay_bound(self):
        for key,bad in (("candidate",{"commit":"0"*40,"tree":CANDIDATE["tree"]}),("data_manifest",pin(b"wrong")),("slot","bad")):
            v=self.value(); v[key]=bad
            with self.assertRaises(ValueError): self.activation(self.tree,v)
        for pair in ((22,24),(24,26)):
            v=self.value(); v["owner"]["fence"],v["owner"]["transport_fence"]=pair
            with self.assertRaises(ValueError): self.activation(self.tree,v)
    def test_03_exact_actual_source_binding(self):
        scope={"pin":pin,"read":lambda p,limit:self.raw["bootstrap"],"__file__":"fixture","DATA_PIN":pin(b"DATA"),"WORKER_MANIFEST":WORKER,"CANDIDATE":CANDIDATE}
        actual=fn(self.tree,"source_binding",scope)()
        self.assertEqual(actual,{"bootstrap_source":pin(self.raw["bootstrap"]),"data_manifest":pin(b"DATA"),"worker_source_manifest":WORKER,"candidate":CANDIDATE,"action":"prepare-unapplied-map"})
    def test_04_actual_workflow_action_guard(self):
        lines=self.raw["workflow"].decode().splitlines()
        start=next(i for i,s in enumerate(lines) if "python3 -B - <<'PY'" in s)
        end=next(i for i in range(start+1,len(lines)) if lines[i].strip()=="PY")
        tree=ast.parse("\n".join(s[10:] for s in lines[start+1:end]))
        code=guard(tree.body,"activation"); v=self.value()
        scope={"need":need,"re":re,"activation":v,"slot":v["slot"],"branch":"maintenance/subject-migration-union-accounting-"+v["slot"]}
        exec(code,scope); v["action"]="account-and-render"
        with self.assertRaises(ValueError): exec(code,scope)
    def test_05_actual_materialize_request_guard(self):
        node=next(n for n in self.tree.body if isinstance(n,ast.FunctionDef) and n.name=="materialize")
        code=guard(node.body,"request"); request={"candidate":CANDIDATE,"action":"prepare-unapplied-map","required_free_bytes":1024**3}
        scope={"need":need,"request":request,"CANDIDATE":CANDIDATE}; exec(code,scope)
        for action,free in (("account-and-render",1024**3),("prepare-unapplied-map",1024**3-1)):
            request.update(action=action,required_free_bytes=free)
            with self.assertRaises(ValueError): exec(code,scope)
    def owner(self,root,change=None):
        folder=root/"output/owner-selection-proposed"; (folder/"rows").mkdir(parents=True)
        entries=[]
        for i in range(251):
            name="owner-selection-proposed/rows/moves-"+str(i)+".json"; raw=encoded({"old_path":"old/"+str(i),"new_path":"new/"+str(i)})
            (root/"output"/name).write_bytes(raw)
            entries.append({"path":"new/"+str(i),"owners":[{"complete_row":{"file":name,"identity":pin(raw)}}]})
        data={"schema":"p196.union-accounting.actual-owner-selection.v1","map_state":"PROPOSED_UNAPPLIED","selected_count":251,"entries":entries,"status":"EXACT_OWNER_ROWS_EXPORTED"}
        if change: change(data)
        (folder/"manifest.json").write_bytes(encoded(data)); (root/"request.json").write_bytes(encoded({"action":"prepare-unapplied-map"}))
        uploaded=[]
        def read(path,limit=32*1024**2):
            b=Path(path).read_bytes(); need(len(b)<=limit,"Fixture cap"); return b
        def bound(path,expected):
            b=read(path); need(pin(b)==expected,"Whole row identity"); return b
        def upload(b,label):
            uploaded.append({"label":label,"body":json.loads(b)}); return pin(b)
        scope={"need":need,"read":read,"parse":json.loads,"pin":pin,"bound":bound,"encoded":encoded,"upload":upload,"CANDIDATE":CANDIDATE,"PurePosixPath":PurePosixPath}
        fn(self.tree,"relative",scope); return fn(self.tree,"direct_owners",scope),uploaded
    def test_06_complete_proposed_251_export(self):
        with tempfile.TemporaryDirectory(prefix="p196-prep-source-fixture-") as t:
            root=Path(t); direct,uploads=self.owner(root); result=direct(root); envelope=uploads[-1]["body"]
            self.assertEqual(result,pin(encoded(envelope))); self.assertEqual(envelope["records"],252)
            self.assertEqual(envelope["map_state"],"PROPOSED_UNAPPLIED")
            self.assertFalse(envelope["sidecar_acceptance"]); self.assertFalse(envelope["publication_performed"])
            self.assertEqual(sum(len(u["body"]["records"]) for u in uploads[:-1]),252)
    def test_07_wrong_state_and_count_rejected(self):
        for key,value in (("map_state","ACTUAL_ISOLATED_CHECKOUT"),("selected_count",247),("selected_count",250),("selected_count",252)):
            with tempfile.TemporaryDirectory(prefix="p196-prep-source-fixture-") as t:
                direct,_=self.owner(Path(t),lambda d:d.update({key:value}))
                with self.assertRaises(ValueError): direct(Path(t))
    def test_08_escaped_duplicate_and_corrupt_rows_rejected(self):
        def escape(d): d["entries"][0]["owners"][0]["complete_row"]["file"]="../outside.json"
        def duplicate(d): d["entries"][1]["owners"]=copy.deepcopy(d["entries"][0]["owners"])
        def corrupt(d): d["entries"][0]["owners"][0]["complete_row"]["identity"]=pin(b"wrong")
        for change in (escape,duplicate,corrupt):
            with tempfile.TemporaryDirectory(prefix="p196-prep-source-fixture-") as t:
                direct,_=self.owner(Path(t),change)
                with self.assertRaises(ValueError): direct(Path(t))
    def test_09_absence_is_not_acceptance(self):
        with tempfile.TemporaryDirectory(prefix="p196-prep-source-fixture-") as t:
            self.assertEqual(fn(self.tree,"direct_owners",{})(Path(t)),{"status":"OWNER_EXPORT_ABSENT","acceptance_inferred":False})

    def capture_scope(self):
        scope={"Path":Path,"PurePosixPath":PurePosixPath,"os":os,"stat":stat,
               "re":re,"json":json,"hashlib":hashlib,"clock":lambda reserve=0:None}
        names={"MAX_INPUT","MAX_CUSTODY_FILES","MAX_MATERIALIZE_COMMANDS",
               "MAX_MATERIALIZE_ENTRIES","CRITICAL_CAPTURE_LIMIT","CRITICAL_MANIFEST_LIMIT",
               "CRITICAL_BODY_LIMIT","CRITICAL_PATHS","EVIDENCE_USED","CANDIDATE","WORKER_MANIFEST"}
        nodes=[n for n in self.tree.body if isinstance(n,ast.Assign)
               and any(isinstance(t,ast.Name) and t.id in names for t in n.targets)]
        exec(compile(ast.Module(body=nodes,type_ignores=[]),"<exact-capture-constants>","exec"),scope)
        for name in ("need","encoded","parse","pin","triple","stamp","real","relative","read",
                     "fresh_dir","write","document","record","all_files","upload_evidence",
                     "critical_capture_directory","critical_source","capture_critical",
                     "publish_critical"):
            fn(self.tree,name,scope)
        uploaded=[]
        def upload(raw,label):
            uploaded.append({"raw":raw,"label":label})
            return {"label":label,**pin(raw),"full_remote_readback":True}
        scope["upload"]=upload
        return scope,uploaded
    def capture_fixture(self,base,bodies=None):
        root=base/"runtime"; root.mkdir()
        temporary=base/"runner-temp"; temporary.mkdir()
        phase=temporary/"p196-accounting-streams-123-1"; phase.mkdir()
        for name,raw in (bodies or {}).items():
            path=root/name; path.parent.mkdir(parents=True,exist_ok=True); path.write_bytes(raw)
        environment={"RUNNER_TEMP":str(temporary),"P196_PHASE_STREAMS":str(phase),
                     "GITHUB_RUN_ID":"123","GITHUB_RUN_ATTEMPT":"1"}
        return root,phase,environment
    def test_10_real_inventory_derived_boundary_and_old_limit(self):
        scope,_=self.capture_scope()
        self.assertEqual(scope["MAX_MATERIALIZE_COMMANDS"],2210)
        self.assertEqual(scope["MAX_MATERIALIZE_ENTRIES"],11318)
        self.assertEqual(scope["MAX_CUSTODY_FILES"],32768)
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            root=Path(t).resolve()
            for i in range(scope["MAX_MATERIALIZE_ENTRIES"]):
                (root/str(i)).touch()
            with self.assertRaisesRegex(ValueError,"Bounded entry inventory"):
                scope["all_files"](root,limit=2048,total_limit=128*1024**2)
            rows,count,size=scope["all_files"](root,limit=scope["MAX_MATERIALIZE_ENTRIES"],total_limit=128*1024**2)
            self.assertEqual((len(rows),count,size),(11318,11318,0))
            (root/"one-too-many").touch()
            with self.assertRaisesRegex(ValueError,"Bounded entry inventory"):
                scope["all_files"](root,limit=scope["MAX_MATERIALIZE_ENTRIES"],total_limit=128*1024**2)
    def test_11_actual_materialization_command_bound(self):
        scope,_=self.capture_scope()
        node=next(n for n in self.tree.body if isinstance(n,ast.FunctionDef) and n.name=="run_process")
        self.assertIsInstance(node.body[0],ast.Expr)
        code=compile(ast.Module(body=[node.body[0]],type_ignores=[]),"<actual-command-bound>","exec")
        scope.update(MODE="prepare",COMMANDS=[None]*2209); exec(code,scope)
        scope["COMMANDS"].append(None)
        with self.assertRaisesRegex(ValueError,"Derived materialization command bound"): exec(code,scope)
        scope["MODE"]="run"; exec(code,scope)
    def test_12_exact_fixed_capture_and_remote_complete_readbacks(self):
        scope,uploads=self.capture_scope()
        bodies={"request.json":b'{"owned":true}\n',"bootstrap-run/command-000/command.json":b'{"argv":["owned"]}\n',
                "bootstrap-run/command-000/stdout":b"whole stdout\0\n",
                "bootstrap-run/command-000/stderr":b"whole stderr\n",
                "bootstrap-run/command-000/outcome.json":b'{"actual_returncode":1}\n',
                "bootstrap-run/run-completion.json":b'{"actual_outer_returncode":1}\n',
                "outer/stdout":b"inner whole stdout\n","outer/stderr":b"inner whole stderr\n",
                "outer/outcome.json":b'{"actual_returncode":1}\n'}
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            root,phase,env=self.capture_fixture(Path(t).resolve(),bodies)
            with mock.patch.dict(os.environ,env):
                first=scope["capture_critical"](root,"run-exit")
                self.assertTrue(first["manifest"]["complete_present_files"])
                capture=scope["capture_critical"](root,"retain-entry")
                with contextlib.redirect_stdout(io.StringIO()) as out:
                    remote=scope["publish_critical"](capture)
                self.assertTrue(remote["full_remote_readback"])
                self.assertIn(remote["git_blob"],out.getvalue())
                for row in capture["manifest"]["entries"]:
                    if row["source"] in bodies:
                        self.assertEqual(row["identity"],pin(bodies[row["source"]]))
                        self.assertEqual((capture["directory"]/row["capture_path"]).read_bytes(),bodies[row["source"]])
                    else:
                        self.assertEqual(row["status"],"ABSENT")
                envelope=json.loads(uploads[-1]["raw"])
                self.assertFalse(envelope["worker_acceptance"])
                self.assertTrue(envelope["bulk_retention_not_required_for_this_capture"])
                self.assertEqual(len(uploads),len(bodies)+3)
                self.assertTrue((phase/"inner-command-capture/custody.remote.json").is_file())
    def test_13_actual_retain_publishes_before_forced_bulk_failure(self):
        scope,uploads=self.capture_scope()
        bodies={"request.json":b"{}\n","outer/outcome.json":b"{}\n",
                "outer/stderr":b"exact inner error\n","bootstrap-evidence/owned.txt":b"x"}
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            root,phase,env=self.capture_fixture(Path(t).resolve(),bodies)
            scope.update(activation=lambda a:(b"activation",{"bootstrap_source_review":pin(b"source"),
                         "input_review":pin(b"input")},root),bound=lambda *a:b"{}",
                         review=lambda *a:None,source_binding=lambda:{},input_binding=lambda r:{})
            actual_all=scope["all_files"]
            reached=[]
            def bounded(path,*args,**kwargs):
                if path==root/"bootstrap-evidence":
                    reached.append("bulk")
                    self.assertTrue(any(x["label"]=="fixed-inner-capture-custody.json" for x in uploads))
                    raise ValueError("Bounded entry inventory")
                return actual_all(path,*args,**kwargs)
            scope["all_files"]=bounded
            with mock.patch.dict(os.environ,env),contextlib.redirect_stdout(io.StringIO()):
                retain=fn(self.tree,"retain",scope)
                with self.assertRaisesRegex(ValueError,"Bounded entry inventory"): retain(types.SimpleNamespace())
            self.assertEqual(reached,["bulk"])
            self.assertTrue((phase/"inner-command-capture/custody.remote.json").is_file())
            self.assertEqual((phase/"inner-command-capture/files/12.body").read_bytes(),b"exact inner error\n")
    def test_14_absence_is_explicit_without_invented_outcome(self):
        scope,_=self.capture_scope()
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            root,phase,env=self.capture_fixture(Path(t).resolve())
            with mock.patch.dict(os.environ,env):
                capture=scope["capture_critical"](root,"run-exit")
            self.assertEqual(len(capture["manifest"]["entries"]),17)
            self.assertTrue(all(r["status"]=="ABSENT" and r["identity"] is None for r in capture["manifest"]["entries"]))
            self.assertFalse(capture["manifest"]["worker_acceptance"])
            self.assertTrue(capture["manifest"]["absent_is_not_worker_outcome"])
            self.assertEqual(capture["manifest"]["captured_body_bytes"],0)
    def test_15_redirected_and_shared_files_are_rejected(self):
        for kind in ("symlink-file","symlink-directory","hardlink"):
            with self.subTest(kind=kind),tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
                scope,_=self.capture_scope(); base=Path(t).resolve()
                root,phase,env=self.capture_fixture(base)
                outside=base/"outside"; outside.mkdir(); (outside/"stderr").write_bytes(b"outside")
                if kind=="symlink-directory":
                    (root/"outer").symlink_to(outside,target_is_directory=True)
                else:
                    (root/"outer").mkdir()
                    if kind=="symlink-file": (root/"outer/stderr").symlink_to(outside/"stderr")
                    else: os.link(outside/"stderr",root/"outer/stderr")
                with mock.patch.dict(os.environ,env):
                    capture=scope["capture_critical"](root,"run-exit")
                row=next(r for r in capture["manifest"]["entries"] if r["source"]=="outer/stderr")
                self.assertEqual(row["status"],"CAPTURE_ERROR")
                self.assertFalse(capture["manifest"]["complete_present_files"])
                self.assertFalse((phase/"inner-command-capture/files/12.body").exists())
    def test_16_file_aggregate_and_changed_copy_boundaries(self):
        scope,_=self.capture_scope()
        self.assertEqual(scope["CRITICAL_CAPTURE_LIMIT"],128*1024**2)
        self.assertEqual(scope["CRITICAL_BODY_LIMIT"],128*1024**2-4*65536)
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            root,phase,env=self.capture_fixture(Path(t).resolve(),{"outer/stderr":b"old"})
            with mock.patch.dict(os.environ,env):
                scope["capture_critical"](root,"run-exit")
                (root/"outer/stderr").write_bytes(b"new")
                changed=scope["capture_critical"](root,"retain-entry")
            self.assertFalse(changed["manifest"]["complete_present_files"])
            self.assertEqual((phase/"inner-command-capture/files/12.body").read_bytes(),b"old")
        for total,good in ((5,True),(6,False)):
            with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
                scope,_=self.capture_scope(); scope["CRITICAL_BODY_LIMIT"]=5
                root,phase,env=self.capture_fixture(Path(t).resolve(),{"outer/stdout":b"ab","outer/stderr":b"x"*(total-2)})
                with mock.patch.dict(os.environ,env): capture=scope["capture_critical"](root,"run-exit")
                self.assertEqual(capture["manifest"]["complete_present_files"],good)
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            scope,_=self.capture_scope(); root,phase,env=self.capture_fixture(Path(t).resolve(),{"outer/stderr":b""})
            with (root/"outer/stderr").open("r+b") as stream: stream.truncate(scope["MAX_INPUT"]+1)
            with mock.patch.dict(os.environ,env): capture=scope["capture_critical"](root,"run-exit")
            self.assertFalse(capture["manifest"]["complete_present_files"])
    def test_17_exact_phase_root_and_attempt_are_required(self):
        for field,value in (("GITHUB_RUN_ATTEMPT","2"),("GITHUB_RUN_ID","abc"),("P196_PHASE_STREAMS","/")):
            with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
                scope,_=self.capture_scope(); root,phase,env=self.capture_fixture(Path(t).resolve())
                env[field]=value
                with mock.patch.dict(os.environ,env):
                    with self.assertRaises(ValueError): scope["critical_capture_directory"]()
    def test_18_remote_failure_keeps_complete_local_originals(self):
        scope,_=self.capture_scope()
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            root,phase,env=self.capture_fixture(Path(t).resolve(),{"outer/stderr":b"preserved despite remote failure\n"})
            with mock.patch.dict(os.environ,env):
                capture=scope["capture_critical"](root,"retain-entry")
                def unavailable(raw,label): raise RuntimeError("owned provider failure")
                scope["upload"]=unavailable
                with self.assertRaisesRegex(RuntimeError,"owned provider failure"): scope["publish_critical"](capture)
            self.assertEqual((phase/"inner-command-capture/files/12.body").read_bytes(),b"preserved despite remote failure\n")
            self.assertTrue((phase/"inner-command-capture/retain-entry.json").is_file())
            self.assertFalse((phase/"inner-command-capture/custody.remote.json").exists())
    def test_19_cumulative_custody_limits_do_not_expand(self):
        scope,_=self.capture_scope()
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            root=Path(t).resolve(); first=root/"first"; second=root/"second"; first.mkdir(); second.mkdir()
            (first/"body").write_bytes(b"abc"); (second/"body").write_bytes(b"d")
            scope["EVIDENCE_USED"].update(entries=0,bytes=1024**3-3)
            scope["upload_evidence"]([("first",first)])
            self.assertEqual(scope["EVIDENCE_USED"]["bytes"],1024**3)
            with self.assertRaisesRegex(ValueError,"Combined fallback evidence bound"):
                scope["upload_evidence"]([("second",second)])
            scope["EVIDENCE_USED"].update(entries=32767,bytes=0)
            scope["upload_evidence"]([("first",first)])
            self.assertEqual(scope["EVIDENCE_USED"]["entries"],32768)
            with self.assertRaisesRegex(ValueError,"Combined fallback evidence bound"):
                scope["upload_evidence"]([("second",second)])
    def test_20_main_preserves_failure_and_captures_retain_exception(self):
        with tempfile.TemporaryDirectory(prefix="p196-capture-fixture-") as t:
            scope,_=self.capture_scope(); root,phase,env=self.capture_fixture(Path(t).resolve(),{"outer/stderr":b"inner\n"})
            log=root/"bootstrap-retain"; log.mkdir()
            scope.update(MODE=None,LOG=log,SIGNAL=None,CAPTURE_ROOT=root,COMMANDS=[],__doc__="owned fixture",
                         argparse=argparse,sys=sys,stop=lambda *a:None,
                         signal=types.SimpleNamespace(SIGTERM=15,SIGINT=2,signal=lambda *a:None))
            def fail(a): raise ValueError("owned bulk retention failure")
            scope.update(materialize=lambda a:0,run_worker=lambda a:68,retain=fail)
            main=fn(self.tree,"main",scope)
            argv=["owned","--mode","retain","--activation","unused","--activation-sha256","0"*64]
            with mock.patch.dict(os.environ,env),mock.patch.object(sys,"argv",argv),contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual(main(),1)
            manifest=json.loads((phase/"inner-command-capture/retain-exit.json").read_bytes())
            row=next(r for r in manifest["entries"] if r["source"]=="bootstrap-retain/failure.json")
            self.assertEqual(row["status"],"COMPLETE_LOCAL_READBACK")
            self.assertIn("owned bulk retention failure",err.getvalue())
        for original,capture_ok,expected in ((68,True,68),(0,False,1),(68,False,68)):
            scope,_=self.capture_scope()
            scope.update(MODE=None,LOG=None,SIGNAL=None,CAPTURE_ROOT=Path("/owned-fixture"),COMMANDS=[],
                         __doc__="owned fixture",argparse=argparse,sys=sys,stop=lambda *a:None,
                         signal=types.SimpleNamespace(SIGTERM=15,SIGINT=2,signal=lambda *a:None),
                         materialize=lambda a:0,run_worker=lambda a:original,retain=lambda a:0,
                         capture_critical=lambda *a:{"manifest":{"complete_present_files":capture_ok}})
            main=fn(self.tree,"main",scope)
            argv=["owned","--mode","run","--activation","unused","--activation-sha256","0"*64]
            with mock.patch.object(sys,"argv",argv),contextlib.redirect_stderr(io.StringIO()):
                self.assertEqual(main(),expected)

if __name__=="__main__":
    p=argparse.ArgumentParser(); p.add_argument("--bootstrap",required=True); p.add_argument("--prior-bootstrap",required=True); p.add_argument("--workflow",required=True)
    ARGS,rest=p.parse_known_args(); unittest.main(argv=[sys.argv[0],*rest])
