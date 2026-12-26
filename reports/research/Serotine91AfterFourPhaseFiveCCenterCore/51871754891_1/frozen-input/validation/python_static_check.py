import ast, hashlib, json, pathlib
root = pathlib.Path("/workspace/scratch/ab208c869d0b/research_cache/q_nine_r1_controller")
raw = (root / "STATIC_INPUTS.json").read_bytes()
m = json.loads(raw)
checks=[]
def check(name, value):
    checks.append({"name":name,"status":"PASS" if value else "FAIL"})
    if not value: raise AssertionError(name)
def sha(s): return hashlib.sha256(s.encode()).hexdigest()
check("source exact bytes",len(m["source"].encode())==m["source_pin"]["bytes"] and sha(m["source"])==m["source_pin"]["sha256"])
check("audit exact bytes",len(m["audit"].encode())==m["audit_pin"]["bytes"] and sha(m["audit"])==m["audit_pin"]["sha256"])
check("guard exact bytes",len(m["controls"]["lean_source.py"].encode())==m["guard_pin"]["bytes"] and sha(m["controls"]["lean_source.py"])==m["guard_pin"]["sha256"])
old=ast.parse(m["original_preparer"])
new=ast.parse(m["prepared"])
class ReverseGuards(ast.NodeTransformer):
    def __init__(self): self.counts={"owner":0,"hash":0}
    def visit_Constant(self,node):
        if node.value==m["new_owner"]:
            self.counts["owner"]+=1
            return ast.copy_location(ast.Constant(value=m["old_owner"]),node)
        if node.value==m["new_hash"]:
            self.counts["hash"]+=1
            return ast.copy_location(ast.Constant(value=m["old_hash"]),node)
        return node
transform=ReverseGuards()
reversed_tree=transform.visit(new)
check("only two expected AST constants replaced",transform.counts=={"owner":1,"hash":1})
check("complete preparer AST exact after guard reversal",ast.dump(reversed_tree,include_attributes=False)==ast.dump(old,include_attributes=False))
counts={"prepare_packet.py":sum(isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) for n in old.body)}
for name,text in m["controls"].items():
    parsed=ast.parse(text)
    check("Python syntax "+name,True)
    check("whole control unchanged "+name,text==m["original_controls"][name])
    counts[name]=sum(isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef)) for n in parsed.body)
guard={}
exec(compile(m["controls"]["lean_source.py"],"unchanged_lean_source.py","exec"),guard)
clean=guard["strip"](m["source"])
check("protected banned-token guard",not list(guard["banned_matches"](clean)))
check("protected custom-metaprogramming guard",not list(guard["meta_matches"](clean)))
check("sole accepted Foundation import",guard["imports"](m["source"])==["P196.Foundations.LychrelDigitSums"])
spec=json.loads(m["input"])
row=spec["modules"][0]
render=row["audit_header"]+"\n".join(row["type_examples"])+"\n"+"".join("#print axioms "+name+"\n" for name in row["endpoints"])
check("full3 native audit renderer",render==m["audit"])
check("no pending token in executable input","PENDING" not in repr(spec))
check("original old-native zero",spec["dependency_compilations"]==0 and spec["dependency_replays"]==0)
check("source-owner guard matches input",row["source"]["original_commit"]==m["new_owner"] and row["source"]["sha256"]==m["new_hash"])
report={"schema":"p196-r91-qnine-r1-static-python-ast-and-source-guard-v1","status":"PASS","check_count":len(checks),"checks":checks,"function_counts":counts,"input_material_sha256":hashlib.sha256(raw).hexdigest(),"python_ast_parser_executed":True,"lexical_guard_executed":True,"generated_controller_executions":0,"native_executions":0,"ref_mutations":0}
(root/"PYTHON_STATIC_REPORT.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":"PASS","checks":len(checks),"function_counts":counts,"native_executions":0}))
