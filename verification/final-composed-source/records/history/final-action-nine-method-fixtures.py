"""Finite SOURCE fixtures; actual execution is pending. No Git, network, worker or native call."""
import argparse, ast, copy, hashlib, json, re, sys, tempfile, types, unittest
from pathlib import Path, PurePosixPath
PINS = {"bootstrap":"7842696348e947041a930bb21da0d6e3c19a23b7c9d864eb4c6479f756108d9b",
        "prior":"a9095c8c14f26168de66e8ed6c4975f87696e85a674b760db17baee3a47b473b",
        "workflow":"bd7a85612a0fea9ac50c0a5e1063e76a587832b7f50df4a58fad3266743b6af9"}
CANDIDATE={"commit":"a886cb099292dc689e0be391034f7849097bd061","tree":"1f55a392b1bd3039f04e93c9aa67a096960621c9"}
WORKER={"bytes":22540,"sha256":"7acc6fe199685e67413ed857b61528df41b0671b5581e04f29ca4306c9bf2cb2","git_blob":"8a1fc72fe9a495bd1fafcc5ea9ec614bef3f27d0"}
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
    def value(self,action="account-and-render"):
        slot="1"*32
        return {"schema":"p196.union-accounting.hosted-activation.v1","candidate":CANDIDATE,"data_manifest":pin(b"DATA"),"slot":slot,"action":action,"custody_ref":"refs/heads/p196-custody/union-accounting-"+slot,"owner":{"executor":"301","fence":23,"transport_fence":25,"publication_owner":"fixture"},"execution_authority":pin(b"grant"),"input_review":pin(b"input"),"bootstrap_source_review":pin(b"source")}
    def test_01_exact_current_and_retained_prior_actions(self):
        self.assertEqual(self.activation(self.tree,self.value())[1]["action"],"account-and-render")
        self.assertEqual(self.activation(self.prior,self.value("prepare-unapplied-map"))[1]["action"],"prepare-unapplied-map")
        for tree,action in ((self.tree,"prepare-unapplied-map"),(self.prior,"account-and-render"),(self.tree,None),(self.tree,"prepare")):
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
        self.assertEqual(actual,{"bootstrap_source":pin(self.raw["bootstrap"]),"data_manifest":pin(b"DATA"),"worker_source_manifest":WORKER,"candidate":CANDIDATE,"action":"account-and-render"})
    def test_04_actual_workflow_action_guard(self):
        lines=self.raw["workflow"].decode().splitlines()
        start=next(i for i,s in enumerate(lines) if "python3 -B - <<'PY'" in s)
        end=next(i for i in range(start+1,len(lines)) if lines[i].strip()=="PY")
        tree=ast.parse("\n".join(s[10:] for s in lines[start+1:end]))
        code=guard(tree.body,"activation"); v=self.value()
        scope={"need":need,"re":re,"activation":v,"slot":v["slot"],"branch":"maintenance/subject-migration-union-accounting-"+v["slot"]}
        exec(code,scope); v["action"]="prepare-unapplied-map"
        with self.assertRaises(ValueError): exec(code,scope)
    def test_05_actual_materialize_request_guard(self):
        node=next(n for n in self.tree.body if isinstance(n,ast.FunctionDef) and n.name=="materialize")
        code=guard(node.body,"request"); request={"candidate":CANDIDATE,"action":"account-and-render","required_free_bytes":1024**3}
        scope={"need":need,"request":request,"CANDIDATE":CANDIDATE}; exec(code,scope)
        for action,free in (("prepare-unapplied-map",1024**3),("account-and-render",1024**3-1)):
            request.update(action=action,required_free_bytes=free)
            with self.assertRaises(ValueError): exec(code,scope)
        # Execute the exact materialize input-count guard, not a reimplemented predicate.
        counts=[n for n in node.body if isinstance(n,ast.Expr)
                and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Name)
                and n.value.func.id=="need" and len(n.value.args)==2
                and isinstance(n.value.args[1],ast.Constant)
                and n.value.args[1].value=="Finite input table"]
        self.assertEqual(len(counts),1)
        count_code=compile(ast.Module(body=counts,type_ignores=[]),"<actual-input-count>","exec")
        for count in (1,128,129,256):
            with self.subTest(admitted_bootstrap_aliases=count):
                exec(count_code,{"need":need,"request":{"inputs":{str(i):{} for i in range(count)}}})
        for count in (0,257):
            with self.subTest(rejected_bootstrap_aliases=count):
                with self.assertRaisesRegex(ValueError,"Finite input table"):
                    exec(count_code,{"need":need,"request":{"inputs":{str(i):{} for i in range(count)}}})
    def owner(self,root,change=None):
        folder=root/"output/owner-selection-proposed"; (folder/"rows").mkdir(parents=True)
        entries=[]
        for i in range(251):
            name="owner-selection-proposed/rows/moves-"+str(i)+".json"; raw=encoded({"old_path":"old/"+str(i),"new_path":"new/"+str(i)})
            (root/"output"/name).write_bytes(raw)
            entries.append({"path":"new/"+str(i),"owners":[{"complete_row":{"file":name,"identity":pin(raw)}}]})
        data={"schema":"p196.union-accounting.actual-owner-selection.v1","map_state":"PROPOSED_UNAPPLIED","selected_count":251,"entries":entries,"status":"EXACT_OWNER_ROWS_EXPORTED"}
        if change: change(data)
        (folder/"manifest.json").write_bytes(encoded(data)); (root/"request.json").write_bytes(encoded({"action":"account-and-render"}))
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
if __name__=="__main__":
    p=argparse.ArgumentParser(); p.add_argument("--bootstrap",required=True); p.add_argument("--prior-bootstrap",required=True); p.add_argument("--workflow",required=True)
    ARGS,rest=p.parse_known_args(); unittest.main(argv=[sys.argv[0],*rest])
