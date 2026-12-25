import hashlib,importlib.util,json,pathlib
root=pathlib.Path("/dev/shm/p196_priority8_preparation")
parser=root/"lean_source.py";raw=parser.read_bytes()
assert hashlib.sha256(raw).hexdigest()=="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
spec=importlib.util.spec_from_file_location("p196_exact_parser",parser);module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
value=json.loads((root/"INPUT_NEW4.json").read_bytes());result={}
for name,row in value["sources"].items():
 data=row["content"].encode();assert len(data)==row["pin"]["bytes"] and hashlib.sha256(data).hexdigest()==row["pin"]["sha256"]
 result[name]=module.imports(row["content"])
out={"schema":"p196-priority8-new4-official-parser-result-v1","imports":result,
 "reparsed_old_sources":0,"new_sources_parsed":4,"compiler_invoked":False,"cache_installed":False,
 "parser_sha256":hashlib.sha256(raw).hexdigest(),"input_sha256":hashlib.sha256((root/"INPUT_NEW4.json").read_bytes()).hexdigest()}
(root/"NEW4_IMPORTS.json").write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
print(json.dumps(out))
