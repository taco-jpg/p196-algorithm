import hashlib, importlib.util, json, pathlib, re, resource, time
resource.setrlimit(resource.RLIMIT_AS, (2*1024**3, 2*1024**3))
resource.setrlimit(resource.RLIMIT_CPU, (60,60))
root=pathlib.Path(__file__).resolve().parent
start=time.monotonic()
raw=(root/"input.json").read_bytes()
cfg=json.loads(raw)
pp=root/"source_rules.py"
assert hashlib.sha256(pp.read_bytes()).hexdigest()==cfg["official_parser"]["sha256"]
spec=importlib.util.spec_from_file_location("exact_lean_source_rules",pp)
rules=importlib.util.module_from_spec(spec)
spec.loader.exec_module(rules)
details={}
for r in cfg["new_sources"]:
    src=r["source"]; pin=r["source_pin"]; data=src.encode()
    assert len(data)==pin["bytes"] and hashlib.sha256(data).hexdigest()==pin["sha256"]
    rb=r["registry"].encode(); rp=r["registry_pin"]
    assert len(rb)==rp["bytes"] and hashlib.sha256(rb).hexdigest()==rp["sha256"]
    clean=rules.strip(src)
    banned=[m.group() for m in rules.banned_matches(clean)]
    meta=[m.group() for m in rules.meta_matches(clean)]
    assert not banned and not meta
    imports=rules.imports(src)
    assert imports==r["expected_direct_imports"]
    registry=json.loads(r["registry"])
    assert set(registry)=={r["project"]}
    p=registry[r["project"]]
    assert p["modules"]==p["roots"]==[r["module"]]
    assert p["endpoints"]==r["endpoints"]
    ns=re.findall(r"(?m)^namespace\s+([\w.]+)",clean)
    assert ns==[r["module"].removeprefix("P196.")]
    declarations=re.findall(r"(?m)^theorem\s+([\w']+)",clean)
    actual=[ns[0]+"."+n for n in declarations]
    assert actual==r["endpoints"]
    audits=re.findall(r"(?m)^#print axioms\s+([\w'.]+)",clean)
    assert audits==declarations
    assert p["endpoint_modules"]=={e:r["module"] for e in actual}
    details[r["module"]]={"manifest":r["manifest"],"source_pin":pin,"direct_imports":imports,
        "endpoints":actual,"axiom_print_commands":audits,"banned_matches":banned,
        "meta_matches":meta,"source_and_registry_hashes_verified":True}
assert len(details)==2
out={"schema":"p196-light6-two-source-official-parser-extension-v1",
 "status":"PASS_LEXICAL_SOURCE_ONLY_NOT_LEAN_ACCEPTANCE",
 "input_sha256":hashlib.sha256(raw).hexdigest(),
 "script_sha256":hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
 "official_parser":cfg["official_parser"],"prior_four_parser":cfg["prior_four_parser"],
 "light6_manifest":cfg["light6_manifest"],"new_sources_parsed":2,"prior_sources_reparsed":0,
 "new_endpoints":2,"combined_selected_modules":6,"combined_endpoints":11,"details":details,
 "elapsed_seconds":time.monotonic()-start,"limits":{"cpu_seconds":60,"address_space_bytes":2*1024**3},
 "compiler":False,"kernel_replay":False,"cache_mutation":False,"ledger_mutation":False,
 "ref_mutation":False,"ready":False}
text=json.dumps(out,indent=2,sort_keys=True)+"\n"
(root/"RECEIPT.json").write_text(text)
print(text,end="")
