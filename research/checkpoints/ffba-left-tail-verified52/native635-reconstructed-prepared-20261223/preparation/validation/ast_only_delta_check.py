from pathlib import Path
import ast, hashlib, json
base=Path(__file__).resolve().parent
pairs=[
 ("provider",base/"baseline/copy_original633_selected310.py",base.parent/"provider/copy_original634_selected313.py"),
 ("harness",base/"baseline/run_new_targets.py",base.parent/"controls/run_new_targets.py"),
 ("runtime",base/"baseline/restore_runtime36.py",base.parent/"controls/restore_runtime36.py")]
def pin(t):
    b=t.encode("utf-8")
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
class Shape(ast.NodeTransformer):
    def visit_Constant(self,n):
        if isinstance(n.value,str): return ast.copy_location(ast.Constant(value="STRING"),n)
        if isinstance(n.value,int) and not isinstance(n.value,bool): return ast.copy_location(ast.Constant(value=0),n)
        return n
    def visit_List(self,n):
        if n.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in n.elts):
            return ast.copy_location(ast.List(elts=[ast.Constant(value=0)],ctx=n.ctx),n)
        return self.generic_visit(n)
    def visit_Name(self,n):
        if n.id in ("copy633","copy634"): n.id="copy_successor"
        if n.id in ("copy633_work","copy634_work"): n.id="copy_successor_work"
        return n
    def visit_Attribute(self,n):
        self.generic_visit(n)
        if n.attr in ("copy633_work","copy634_work"): n.attr="copy_successor_work"
        return n
    def visit_FunctionDef(self,n):
        if n.name in ("copy633","copy634"): n.name="copy_successor"
        return self.generic_visit(n)
def shape(t):
    return ast.dump(Shape().visit(ast.parse(t)),include_attributes=False)
def ints(t):
    return [[x.value for x in n.elts] for n in ast.walk(ast.parse(t)) if isinstance(n,ast.List) and n.elts and all(isinstance(x,ast.Constant) and isinstance(x.value,int) and not isinstance(x.value,bool) for x in n.elts)]
checks=[]
for name,old,new in pairs:
    a=old.read_text(encoding="utf-8"); b=new.read_text(encoding="utf-8")
    checks.append({"name":name+" complete AST shape unchanged modulo reviewed constants/names","pass":shape(a)==shape(b),"old":pin(a),"current":pin(b)})
    if name=="provider":
        checks.append({"name":"Only the two explicit numeric-list value/cardinality changes","pass":ints(a)==[[645],[1]] and ints(b)==[[646,647,648],[1,2,3]],"old":ints(a),"current":ints(b)})
result={"schema":"p196-native635-ast-only-delta-check/v1","status":"PASS" if all(x["pass"] for x in checks) else "FAIL","checks":checks,"subject_imports":0,"subject_execution":0,"provider_execution":0,"lean":0,"checker":0}
(base/"ast_only_validation.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
print(json.dumps(result,indent=2))
if result["status"]!="PASS": raise SystemExit(2)
