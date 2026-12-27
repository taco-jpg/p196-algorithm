function buildTransport(input,H,R){
 const body=x=>typeof x==="string"?x:x.text, clone=x=>JSON.parse(JSON.stringify(x));
 const files={},frames=[],prefix=input.prefix,before=input.before;
 function rep(file,s,a,b,count=1,label=""){
  if(s.split(a).length-1!==count)throw Error(label+" exact occurrence mismatch");
  frames.push({file,label,count,before:a,after:b});return s.split(a).join(b);
 }
 function block(file,name){const b=R.blocks(body(before[file])).list.find(x=>x.name===name);if(!b)throw Error("missing "+name);return b.body;}
 const snap=input.snapshot,manifest=snap.manifest.text,mp=H(manifest);
 if(snap.commit.sha!==snap.manifest.commit||snap.cache.entry.type!=="tree")throw Error("actual snapshot missing");
 const binding={schema:"p196-git-origin-cache-binding-v1",status:"ACTUAL_DATA_SNAPSHOT_BOUND_RUNTIME_PENDING",
  snapshot_commit:snap.commit.sha,snapshot_tree:snap.commit.tree.sha,snapshot_cache_tree:snap.cache.entry.sha,
  snapshot_cache_path_chain:snap.cache.chain,snapshot_actual_metadata:snap.commit,
  cache_prefix:"research/checkpoints/nine-source-git-transport-recovery/cache",
  manifest_origin:{commit:snap.commit.sha,path:snap.manifest.path,...mp},
  manifest_local_file:"GIT_ORIGIN_CACHE_MANIFEST.json",
  original_address_count:153,original_api_commit_count:28,historical_git_fetches:0,original_endpoint_requests:0,
  opaque_payloads_read_during_preparation:0,
  original_authority:"Unchanged original API commit/tree/path/leaf records, original byte/SHA256/Git pins, and all existing source/acceptance/type/closure checks.",
  transport_authority:"Current HEAD must contain the exact actual snapshot cache subtree. Historical Git availability and local historical commit existence are not inferred.",
  qualification:"Actual DATA predecessor is bound. Runtime publication, fresh Root and independent current controls, and Root activation remain pending."};
 files["git_origin_cache.py"]=input.adapter;
 files["GIT_ORIGIN_CACHE_MANIFEST.json"]=manifest;
 files["ORIGIN_CACHE_BINDING.json"]=JSON.stringify(binding,null,2)+"\n";
 let legacy=body(before["restore_original_members.py"]);
 legacy=rep("restore_original_members.py",legacy,block("restore_original_members.py","fetch_commit"),
  'def verify_origin_commit(commit):\n    assert is_hex(commit,40)\n    assert ORIGIN_CACHE.root==ROOT.resolve()\n    return ORIGIN_CACHE.commit_metadata(commit)\n\n',1,
  "historical commit verification uses original API metadata");
 legacy=rep("restore_original_members.py",legacy,
  '    fetch_commit(binding["commit"])\n    origin=binding["commit"]+":"+str(relative(binding["path"]))\n    assert git("rev-parse",origin).decode().strip()==binding["git_blob"]\n    data=git("show",origin)\n',
  '    verify_origin_commit(binding["commit"])\n    data=ORIGIN_CACHE.read(binding,binding["bytes"])\n',1,
  "bound original bytes use exact cached address");
 files["restore_original_members.py"]=legacy;
 let union=body(before["restore_union91.py"]);
 union=rep("restore_union91.py",union,block("restore_union91.py","ensure_commit"),
  'def verify_origin_commit(root, commit, verified):\n    require(re.fullmatch(r"[0-9a-f]{40}", commit or "") is not None, "Missing immutable origin commit")\n    require(ORIGIN_CACHE.root == Path(root).resolve(), "Origin-cache root differs")\n    metadata = ORIGIN_CACHE.commit_metadata(commit)\n    verified.add(commit)\n    return metadata\n\n',1,
  "historical commit fetch replaced with API-origin verification");
 union=rep("restore_union91.py",union,
  '    ensure_commit(root, commit, fetched)\n    target = commit + ":" + path\n    actual_blob = subprocess.check_output(["git", "-C", str(root), "rev-parse", target], timeout=60).decode().strip()\n    actual_size = int(subprocess.check_output(["git", "-C", str(root), "cat-file", "-s", target], timeout=60))\n    require(actual_blob == origin["git_blob"] and actual_size == origin["bytes"], "Actual Git path pin mismatch")\n    data = subprocess.check_output(["git", "-C", str(root), "show", target], timeout=120)\n    require(pins(data) == {k: origin[k] for k in ("bytes", "sha256", "git_blob")}, "Complete Git bytes mismatch")\n    reads.append({"commit": commit, "path": path, **pins(data)})\n',
  '    verify_origin_commit(root, commit, fetched)\n    data = ORIGIN_CACHE.read(origin, maximum, reads)\n    require(pins(data) == {k: origin[k] for k in ("bytes", "sha256", "git_blob")}, "Complete original bytes mismatch")\n',1,
  "bounded union member read from exact cache");
 union=rep("restore_union91.py",union,
  '    ensure_commit(root, carrier["commit"], fetched)\n    tree = subprocess.check_output(["git", "-C", str(root), "rev-parse", carrier["commit"] + "^{tree}"], timeout=60).decode().strip()\n    require(tree == carrier["tree"], "Actual receiver data tree differs")\n',
  '    original_metadata = verify_origin_commit(root, carrier["commit"], fetched)\n    tree = original_metadata["tree"]["sha"]\n    require(tree == carrier["tree"], "Original receiver API data tree differs")\n',1,
  "receiver original tree retains actual API identity");
 files["restore_union91.py"]=union;
 let ctl=body(before["prepare_nine_union91_gate.py"]);
 const loader='def origin_cache():\n    global _ORIGIN_CACHE\n    if _ORIGIN_CACHE is None:\n        path=HERE/"git_origin_cache.py"\n        pin=INPUT_PINS["git_origin_cache.py"]\n        check(path,pin["sha256"],pin["bytes"])\n        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==pin["git_blob"]\n        spec=importlib.util.spec_from_file_location("r95_exact_origin_cache",path)\n        module=importlib.util.module_from_spec(spec)\n        spec.loader.exec_module(module)\n        _ORIGIN_CACHE=module.load(ROOT,HERE,INPUT_PINS["ORIGIN_CACHE_BINDING.json"],INPUT_PINS["GIT_ORIGIN_CACHE_MANIFEST.json"])\n    return _ORIGIN_CACHE\n\n\n';
 ctl=rep("prepare_nine_union91_gate.py",ctl,"\ndef sha(","\n_ORIGIN_CACHE=None\n\ndef sha(",1,"cache instance");
 ctl=rep("prepare_nine_union91_gate.py",ctl,"def load_scope(",loader+"def load_scope(",1,"explicit cache loader");
 ctl=rep("prepare_nine_union91_gate.py",ctl,block("prepare_nine_union91_gate.py","review_bytes"),
  'def review_bytes(pin,historical=False):\n    assert is_hex(pin["commit"],40) and is_hex(pin["sha256"],64) and is_hex(pin["git_blob"],40)\n    origin=pin["commit"]+":"+str(relative(pin["path"]))\n    raw=origin_cache().read(pin,pin["bytes"]) if historical else git("show",origin)\n    assert len(raw)==pin["bytes"] and sha(raw)==pin["sha256"]\n    if not historical:\n        assert git("rev-parse",origin).decode().strip()==pin["git_blob"]\n    if pin.get("local_file") is not None:\n        path=HERE/relative(pin["local_file"])\n        assert path.read_bytes()==raw\n        assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==pin["git_blob"]\n    return raw\n\n\n',1,
  "explicit historical source-review mode; current controls stay Git-bound");
 ctl=rep("prepare_nine_union91_gate.py",ctl,
  '    commits.update(t[role+"_origin_commit"] for t in scope["targets"] for role in ("source","audit"))\n    commits.update(pin["commit"] for pin in reviews)\n    commits.update(pin["commit"] for _,pin in control_reviews)\n',
  '    commits.update(pin["commit"] for _,pin in control_reviews)\n',1,
  "remove historical mathematical commits from current fetch set");
 ctl=rep("prepare_nine_union91_gate.py",ctl,'    binding,received,descriptor_raw=union_module().receiving_ready(HERE)\n',
  '    cache=origin_cache()\n    record("historical-origin-cache.json",cache.summary())\n    binding,received,descriptor_raw=union_module().receiving_ready(HERE)\n',1,
  "authenticate complete cache metadata before source checks");
 ctl=rep("prepare_nine_union91_gate.py",ctl,
  '            origin=target[role+"_origin_commit"]+":"+str(relative(target[role+"_origin_path"]))\n            assert git("rev-parse",origin).decode().strip()==target[role+"_git_blob"]\n            assert git("show",origin)==path.read_bytes()\n',
  '            origin={"commit":target[role+"_origin_commit"],"path":str(relative(target[role+"_origin_path"])),\n                "bytes":target[role+"_bytes"],"sha256":target[role+"_sha256"],"git_blob":target[role+"_git_blob"]}\n            assert cache.read(origin,target[role+"_bytes"])==path.read_bytes()\n',1,
  "source and audit retain original pins and complete equality");
 ctl=rep("prepare_nine_union91_gate.py",ctl,'review_bytes(target["original_source_review"])',
  'review_bytes(target["original_source_review"],historical=True)',1,"mathematical source reviews use historical cache");
 ctl=rep("prepare_nine_union91_gate.py",ctl,'    assert review["received1912_binding_ready"] is True\n',
  '    assert review["received1912_binding_ready"] is True\n    assert review["historical_origin_cache_ready"] is True\n    assert review["historical_git_fetches"]==0 and review["original_authority_preserved"] is True\n',1,
  "fresh transport-control literals");
 ctl=rep("prepare_nine_union91_gate.py",ctl,'        "native1912_expected": "NATIVE_1912_EXPECTED.json"\n',
  '        "native1912_expected": "NATIVE_1912_EXPECTED.json",\n        "origin_cache_adapter": "git_origin_cache.py",\n        "origin_cache_binding": "ORIGIN_CACHE_BINDING.json",\n        "origin_cache_manifest": "GIT_ORIGIN_CACHE_MANIFEST.json"\n',1,
  "20 exact current control roles");
 const oldLoader=block("prepare_nine_union91_gate.py","union_module");
 ctl=rep("prepare_nine_union91_gate.py",ctl,oldLoader,
  oldLoader.replace('    spec.loader.exec_module(module)\n','    spec.loader.exec_module(module)\n    module.ORIGIN_CACHE=origin_cache()\n'),1,
  "inject verified cache into union restorer");
 ctl=rep("prepare_nine_union91_gate.py",ctl,'    spec.loader.exec_module(adapter)\n    extra=adapter.restore',
  '    spec.loader.exec_module(adapter)\n    adapter.ORIGIN_CACHE=origin_cache()\n    extra=adapter.restore',1,
  "inject verified cache into legacy restorer");
 const im=/^INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS=/m.exec(ctl);
 if(!im)throw Error("Missing INPUT_PINS frame");
 const ip=JSON.parse(im[1]);
 for(const name of ["restore_original_members.py","restore_union91.py","git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json"]){
  const p=H(files[name]);ip[name]=name.startsWith("restore_")?{bytes:p.bytes,sha256:p.sha256}:p;
 }
 ctl=rep("prepare_nine_union91_gate.py",ctl,im[0],"INPUT_PINS="+JSON.stringify(ip,null,1)+"\nCONTROL_PATHS=",1,"exact embedded transport pins");
 for(const label of ["CONTROL_FILES","EXECUTABLE_INPUT_FILES"]){
  const m=new RegExp("^"+label+"=(\\[[\\s\\S]*?\\n\\])","m").exec(ctl);
  if(!m)throw Error("Missing "+label);
  const list=JSON.parse(m[1]);list.push("git_origin_cache.py","ORIGIN_CACHE_BINDING.json","GIT_ORIGIN_CACHE_MANIFEST.json");
  if(new Set(list).size!==list.length)throw Error("Duplicate executable input");
  ctl=rep("prepare_nine_union91_gate.py",ctl,m[0],label+"="+JSON.stringify(list,null,1),1,label+" adds exact cache inputs");
 }
 files["prepare_nine_union91_gate.py"]=ctl;
 const scope=clone(JSON.parse(body(before["scope.json"])));
 scope.status="PREPARED_INACTIVE";
 for(const key of ["source_commit","activation_base","root_control_review","independent_control_review"])scope[key]=null;
 files["scope.json"]=JSON.stringify(scope,null,2)+"\n";
 const contract=clone(input.contract);
 contract.reviewed_commit=null;contract.source_identity_binding_pending=true;contract.current_approval=false;
 for(const [role,name] of Object.entries({controller:"prepare_nine_union91_gate.py",additional_original_restorer:"restore_original_members.py",
  union_restorer:"restore_union91.py",origin_cache_adapter:"git_origin_cache.py",origin_cache_binding:"ORIGIN_CACHE_BINDING.json",
  origin_cache_manifest:"GIT_ORIGIN_CACHE_MANIFEST.json"}))contract.roles[role]={path:prefix+"/"+name,...H(files[name])};
 Object.assign(contract.required_literals,{historical_origin_cache_ready:true,historical_git_fetches:0,original_authority_preserved:true});
 contract.review_requirements=[
  "Inspect the exact mapped reader, complete call-site frames and inverses; missing or duplicate addresses fail closed.",
  "Authenticate the actual DATA snapshot, all 153 original paths and 28 original API records, and the current-HEAD cache subtree.",
  "Keep original provenance separate from transport; no historical local-Git existence or availability claim is made.",
  "Verify complete original byte/SHA256/Git-blob equality and unchanged caller caps. Downstream byte-format parsing remains unchanged.",
  "Verify all acceptance, stage, dependency, source/audit/full-type, resource, archive and official-checker guards remain outside the bounded replacements.",
  "Verify repaired restore_carrier is byte-identical and was not claimed to execute in the later Git-preflight failure.",
  "Authenticate all 20 current roles against the actual new runtime core; c822 control counts remain historical.",
  "Verify all nine source/audit/genuine packets, 91 providers, 111 grafts, workflow and native stage body remain unchanged.",
  "Require distinct fresh Root and R126 current controls; DATA author R134 and runtime author Incoming are not independent reviewers of their own work.",
  "Keep source/activation/review freeze fields null until the documented binding and Root activation."];
 contract.transport_revision={baseline_source_core:input.baseline_source_core,actual_snapshot_commit:snap.commit.sha,
  original_addresses:153,original_api_commits:28,opaque_payload_entries:14,historical_git_fetches:0,
  current_git_controls_preserved:true,source_audit_changes:0,workflow_changed:false,native_stage_logic_changed:false,
  previous_control_counts_historical_only:true,root_control_pending:true,independent_control_pending:true};
 if(contract.restoration_revision){contract.historical_restoration_revision=contract.restoration_revision;delete contract.restoration_revision;}
 files["CONTROL_REVIEW_CONTRACT.json"]=JSON.stringify(contract,null,2)+"\n";
 files["READINESS.json"]=JSON.stringify({schema:"p196-nine-origin-cache-readiness-v1",status:"PREPARED_INACTIVE",
  source_core:null,actual_data_snapshot:snap.commit.sha,current_control_reviews:null,activation_base:null,
  new_modules:9,new_endpoints:9,old_providers:91,new_native_stages:27,original_addresses:153,opaque_members:14,
  historical_commit_fetches:0,source_audit_changed:false,workflow_changed:false,native_execution:false,
  original_endpoint_requests:0,artifact_payload_reads_during_preparation:0,
  pending:["actual runtime publication and binding","fresh Root current controls","fresh R126 independent controls","Root-owned activation"]},null,2)+"\n";
 return{files,frames,contract,scope,binding,input_pins:ip};
}
