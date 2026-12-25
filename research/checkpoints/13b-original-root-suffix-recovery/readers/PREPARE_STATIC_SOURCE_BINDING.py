import json,hashlib,sys,types
from pathlib import Path
spec=json.loads(sys.stdin.read())
sha=lambda x:hashlib.sha256(x).hexdigest()
out=Path("/tmp/p196_publication_original_root_suffix_preparation")
out.mkdir(parents=True,exist_ok=True)
parser=spec["parser"].encode()
assert sha(parser)==spec["parser_sha256"]
ns={"__name__":"lean_source_static_only"}
exec(compile(parser,"accepted_tools_lean_source.py","exec"),ns)
root=Path("/tmp/p196_publication_original_head17_complementary_failed01/original/source")
pins={p["module"]:p for p in spec["parents"]}
texts={}
rows=[]
for module,p in pins.items():
    raw=(root/p["path"]).read_bytes()
    assert sha(raw)==p["sha256"],module
    text=raw.decode("utf-8")
    imports=[m for m in ns["imports"](text) if m.startswith("P196.")]
    assert imports==p["imports"],(module,imports,p["imports"])
    texts[module]=text
    rows.append({"module":module,"path":p["path"],"sha256":sha(raw),"bytes":len(raw),"imports":imports})
raw=spec["source"].encode("utf-8")
assert sha(raw)==spec["source_sha256"]
texts[spec["target"]]=spec["source"]
todo=[spec["target"]];seen=set();graph={}
while todo:
    module=todo.pop()
    if module in seen:continue
    assert module in texts,module
    seen.add(module)
    graph[module]=[m for m in ns["imports"](texts[module]) if m.startswith("P196.")]
    todo.extend(graph[module])
assert seen==set(pins)|{spec["target"]}
stripped=ns["strip"](spec["source"])
assert not list(ns["banned_matches"](stripped))
assert not list(ns["meta_matches"](stripped))
record={"schema":"p196-original-root-suffix-static-source-binding-v1","status":"STATIC_SOURCE_IMPORT_IDENTITY_PASS_KERNEL_PENDING","accepted_base":"76da0887bd8878728251c3dac5412ad06250bcce","new_source_sha256":spec["source_sha256"],"accepted_parent_proof_sha256":spec["accepted_parent_proof_sha256"],"parent_count":len(rows),"closure_count":len(seen),"selected_parent_bytes_origin":"Existing extracted original complementary Hosted01 source payloads, already bound to accepted76da parent identities; no archive or object pass repeated.","existing_intake_commit":"6c85ff3fb13a7fa0bb7642a8a61f914cd533a3a9","parser_sha256":spec["parser_sha256"],"actual_parent_sources":rows,"actual_import_graph":dict(sorted(graph.items())),"banned_source_tokens":[],"new_meta_source_tokens":[],"compiler_runs":0,"query_runs":0,"model_runs":0,"artifact_downloads":0}
s=json.dumps(record,indent=2,ensure_ascii=False)+"\n"
(out/"STATIC_SOURCE_BINDING.json").write_text(s)
(out/"RootSuffix.lean.txt").write_text(spec["source"])
print(s)
