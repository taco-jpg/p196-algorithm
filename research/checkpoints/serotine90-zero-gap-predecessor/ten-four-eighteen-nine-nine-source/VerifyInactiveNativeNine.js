function utf8Bytes(s) {
  const out=[];
  for (const ch of s) {
    const n=ch.codePointAt(0);
    if (n>=0xd800 && n<=0xdfff) throw Error("unpaired surrogate");
    if(n<0x80)out.push(n);
    else if(n<0x800)out.push(0xc0|(n>>>6),0x80|(n&63));
    else if(n<0x10000)out.push(0xe0|(n>>>12),0x80|((n>>>6)&63),0x80|(n&63));
    else out.push(0xf0|(n>>>18),0x80|((n>>>12)&63),0x80|((n>>>6)&63),0x80|(n&63));
  }
  return out;
}
function sha1Bytes(bytes){
  const data=bytes.slice(),bits=bytes.length*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(let n=24;n>=0;n-=8)data.push((hi>>>n)&255);
  for(let n=24;n>=0;n-=8)data.push((lo>>>n)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let pos=0;pos<data.length;pos+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++){const p=pos+4*i;w[i]=(data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3];}
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d);
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const z=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=z;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(n=>(n>>>0).toString(16).padStart(8,"0")).join("");
}
function gitIdentity(s) {
  const bytes=utf8Bytes(s);
  return {git_blob:sha1Bytes(utf8Bytes("blob "+bytes.length+"\0").concat(bytes)),bytes:bytes.length};
}

function verifyInactiveNativeNine(input) {
  const checks=[];
  const check=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>s.split(t).length-1;
  const pin=(text,expected)=>gitIdentity(text).git_blob===expected;
  const generated=Function(input.builder+";return buildInactiveNativeNine;")()(input.builder_input);
  const maps=generated.maps;
  const manifest=input.manifest;
  const sourceRows=JSON.parse(input.builder_input.documents.sources.text).files;
  const depRows=JSON.parse(input.builder_input.documents.dependencySources.text).files;
  const byModule=new Map([...sourceRows,...depRows].map(row=>[row.module,row.source]));
  const api=JSON.parse(input.builder_input.documents.api.text);
  const fullTypes=JSON.parse(input.builder_input.documents.types.text);
  const audits=JSON.parse(input.builder_input.documents.audits.text).files;
  const runtime=JSON.parse(input.builder_input.documents.runtimeInputs.text);
  check("Exact effective annex and independent51",input.builder_input.annex_index==="b584d13e065532f12678f81e53247a47dd6b2380"
    &&input.builder_input.annex_peer==="46aeeb8e5f7de21310a5452251ba746a861c2dee");
  for(const [name,row] of Object.entries(input.builder_input.documents))check("Literal annex document "+name,pin(row.text,row.git_blob));
  check("All generated target constants reproduce byte-exactly",generated.constants===input.constants);
  check("Whole registry draft reproduces",same(generated.registry,input.registry));
  check("Whole pending parent file reproduces",same(generated.pending,input.pending));
  check("Complete nine-module/eleven-endpoint/120-argument scope",
    maps.APPLICATION_MODULES.length===9&&maps.APPLICATION_AUDITS.length===11
    &&same(Object.values(maps.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[8,0,10,10,23,9,9,9,9,24,9])
    &&Object.values(maps.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===120);
  check("Fresh standard allowance distinct from inherited Std",
    same(maps.APPLICATION_STANDARD_IMPORTS,[])&&same(maps.APPLICATION_SOURCE_GRAPH_STANDARD_IMPORTS,["Std"]));
  check("Exact21-node/12-dependency graph",maps.APPLICATION_SOURCE_GRAPH.length===21
    &&maps.APPLICATION_IMPORTED_MODULES.length===12&&byModule.size===21);
  for(const node of maps.APPLICATION_SOURCE_GRAPH){
    const raw=byModule.get(node.module);
    check("Source graph literal "+node.module,typeof raw==="string"&&pin(raw,node.git_blob)
      &&gitIdentity(raw).bytes===node.bytes);
    const imports=[...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
    check("Exact imports "+node.module,same(imports,node.imports));
  }
  for(const row of sourceRows){
    check("Unchanged source-copy binding "+row.module,
      generated.sourceCopies.some(r=>r.source===row.source&&r.git_blob===row.git_blob&&r.canonical_path===row.canonical_path));
  }
  for(const module of api.modules){
    const source=byModule.get(module.module);
    for(const e of module.endpoints){
      const a=audits.find(x=>x.module===module.module);
      const header=e.full_public_type.replace(/^theorem\s+[A-Za-z0-9_]+/,"example");
      check("Complete endpoint and imported example "+e.name,
        count(source,e.full_public_type+" := by")===1
        &&count(a.source,header+" := by")===1
        &&maps.APPLICATION_PUBLIC_TYPES[e.name]===e.full_public_type
        &&maps.APPLICATION_RESULT_TYPES[e.name]===e.result_type
        &&maps.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e.name]===e.explicit_argument_count);
    }
  }
  for(const row of audits){
    check("Byte-exact audit "+row.module,pin(row.source,row.git_blob)
      &&generated.auditCopies.some(x=>x.git_blob===row.git_blob&&x.source===row.source)
      &&[...row.source.matchAll(/^example\b/gm)].length===row.endpoints.length);
  }
  for(const [index,row]of fullTypes.full_support_literals.entries()){
    check("Whole support literal "+index+" "+row.name,
      row.matching_source_modules.some(m=>byModule.get(m).includes(row.full_literal)));
  }
  check("All thirty support records retained",same(maps.APPLICATION_SUPPORT_LITERALS,fullTypes.full_support_literals)
    &&maps.APPLICATION_SUPPORT_LITERALS.length===30);
  const roots=maps.APPLICATION_MODULES;
  check("Fresh topological order and disjoint product set",roots.every((m,n)=>maps.APPLICATION_FRESH_DEPENDENCIES[m].every(d=>roots.indexOf(d)<n))
    &&maps.APPLICATION_FRESH_PRODUCT_PATHS.length===63&&new Set(maps.APPLICATION_FRESH_PRODUCT_PATHS).size===63
    &&!maps.APPLICATION_FRESH_PRODUCT_PATHS.some(p=>maps.PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS.includes(p)));
  check("Conditional63/441 + original423 seven =64/448",maps.PLANNED_PARENT_MODULES_IF_ORIGINAL239_SUCCEEDS.length===63
    &&maps.PLANNED_RETAINED_MODULES_IF_ORIGINAL239_SUCCEEDS.length===64
    &&maps.PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS.length===448);
  check("All actual parent fields are NULL",Object.entries(input.pending).filter(([k])=>!["schema","status","required_successful_parent","required_invariants"].includes(k)).every(([,v])=>v===null));
  check("Parent remains explicitly unbound",input.pending.status==="UNBOUND_NO_RUNTIME_ADMISSION");
  check("No synthetic current accepted key map",!("APPLICATION_ACCEPTED_KEYS" in maps)
    &&input.pending.accepted_module_keys===null&&input.pending.raw_ledger===null);
  const controller=input.controller;
  check("Exact current constants pin",count(controller,'CONSTANTS_BLOB = "'+gitIdentity(input.constants).git_blob+'"')===1);
  check("Exact registry and NULL parent pins",controller.includes('REGISTRY_BLOB = "'+gitIdentity(JSON.stringify(input.registry,null,2)+"\n").git_blob+'"')
    &&controller.includes('PENDING_PARENT_BLOB = "'+gitIdentity(JSON.stringify(input.pending,null,2)+"\n").git_blob+'"'));
  check("Whole header and example delimiter checks",count(controller,'header + " := by"')===2
    &&controller.includes('re.findall(r"^example\\b"')&&controller.includes('re.findall(r"^#print axioms'));
  check("Explicit complete registry checks",controller.includes('project["roots"] == project["modules"] == t.APPLICATION_MODULES')
    &&controller.includes('project["endpoint_modules"] == {')
    &&controller.includes('"Canonical registry differs from exact staged draft"'));
  check("Exact46-field manifest comparison included",
    controller.includes('candidate == expected_manifest(git_blob(current_reader), None)')
    &&Object.keys(manifest).length===46);
  const start=controller.indexOf("    return {",controller.indexOf("def expected_manifest("));
  const end=controller.indexOf("\n\n\ndef main",start);
  const expression=controller.slice(start+11,end).trim()
    .replace(/\bdict\((t\.[A-Z_]+)\)/g,"clone($1)")
    .replace(/\blist\((t\.[A-Z_]+)\)/g,"clone($1)")
    .replace(/\bNone\b/g,"null").replace(/\bFalse\b/g,"false");
  const evaluated=Function("t","controller_blob","CONSTANTS_BLOB","REGISTRY_BLOB","PENDING_PARENT_BLOB","clone","return ("+expression+");")(
    maps,gitIdentity(controller).git_blob,gitIdentity(input.constants).git_blob,
    gitIdentity(JSON.stringify(input.registry,null,2)+"\n").git_blob,
    gitIdentity(JSON.stringify(input.pending,null,2)+"\n").git_blob,x=>JSON.parse(JSON.stringify(x)));
  check("Complete literal expected_manifest matches all46 fields",same(evaluated,manifest));
  check("NULL base/run/receipt/ledger/keys/owners preserved",
    ["base_commit","source_commit","run_id","job_id","attempt","carrier","acceptance","ledger","same_object_keys","owners"].every(k=>manifest[k]===null)
    &&manifest.runtime_ready===false&&manifest.workflow_source_git_blob===null);
  check("Predicted448/511 remain conditional with observationsNULL",
    manifest.conditional_preserved_products===448&&manifest.conditional_final_products===511
    &&manifest.observed_preserved_products===null&&manifest.observed_final_products===null
    &&manifest.conditional_count_premise==="COMPLETED_ORIGINAL239_441_PLUS_AUTHENTICATED_ORIGINAL423_7");
  check("Both NULL and non-NULL unreviewed parents are blocked",
    controller.includes('require(not missing, "Original239 authority is unbound: "')
    &&controller.includes('raise RuntimeError("The current checkpoint contains no reviewed original239 authentication adapter; runtime remains disabled")'));
  check("No mutation/compiler/replay/network path in current input module",
    !/subprocess|extractall|write_bytes|write_text|os\.replace|urlopen|requests\.|Popen|exec\(/.test(controller));
  check("Stable regular-file and JSON guards retained",
    controller.includes("os.O_RDONLY | os.O_NOFOLLOW")&&controller.includes("_stable(path.lstat()) == _stable(before)")
    &&controller.includes('require(key not in result')&&controller.includes('parse_constant=bad_constant'));
  check("Canonical tools remain exact",maps.CANONICAL_VERIFIER.git_blob==="10fbd2b28ebef21370adac7f9a18f0a91632b5d3"
    &&maps.SOURCE_VALIDATOR.git_blob==="e5be91155c1263d12742047dee17bfc1a831b411"
    &&controller.includes('"Protected canonical engine changed"'));
  const supplier=input.supplier;
  check("Supplier pins the exact current reader",supplier.includes('CURRENT_INPUTS_BLOB = "'+gitIdentity(controller).git_blob+'"'));
  check("Read-only supplier has no write or native/provider path",
    !/subprocess|Popen|write_bytes|write_text|extractall|os\.replace|urlopen|requests\.|urllib|chmod|unlink/.test(supplier));
  check("Original423 exact accepted metadata pins",
    ["554c37d20e95ddf5ac4635e2a66f38d3783f107e","45e87a634b92f2d17a4a8ea4b0fd9698c73fdd62","2626dbfa86536a7e23eea7cb4880f6da7f929676","162cc64def60f9d0af4c044734545b28bb230e4f"].every(p=>supplier.includes(p)));
  const records=input.builder_input.supplier_records;
  for(const key of ["originalVerification","originalDependencies","originalBinding","originalTrace"]){
    check("Unchanged raw supplier authority "+key,pin(records[key].text,records[key].git_blob));
  }
  const report=JSON.parse(records.originalVerification.text),deps=JSON.parse(records.originalDependencies.text),binding=JSON.parse(records.originalBinding.text),trace=JSON.parse(records.originalTrace.text);
  const expected=runtime.existing423,foundation=runtime.required_foundation_match, module=expected.module;
  check("Actual saved original423 report/source/key",
    report.status==="passed"&&report.errors.length===0
    &&report.source_commit===expected.historical_authority.original_source
    &&report.source_modules_sha256[module]===expected.source.sha256
    &&report.phases.kernel_replay.accepted_module_keys[module]===expected.historical_authority.original_accepted_module_key
    &&report.phases.kernel_replay.incomplete_count===0);
  check("Actual saved original423 dependencies and Foundation equality",
    same(deps.records[module],expected.expected_original_dependency_record)
    &&same(deps.records[foundation.module],foundation.original_dependency_record));
  check("Actual saved original provider IDs",binding.run_id===expected.historical_authority.original_run
    &&binding.job_id===expected.historical_authority.original_job
    &&binding.source_commit===expected.historical_authority.original_source);
  const theoremMessage="'"+expected.public_export+"' depends on axioms: [propext, Quot.sound]";
  check("Actual original trace axiom and scope qualification",
    trace.log.filter(x=>x.message.includes(theoremMessage)).length===1
    &&same(Object.keys(report.endpoint_audits),["Incoming1000PredecessorControls"])
    &&supplier.includes('"Unexpected original imported-audit scope"'));
  check("Exact original seven product source bindings",
    expected.seven_original_products.length===7&&new Set(expected.seven_original_products.map(x=>x.path)).size===7
    &&same(maps.ORIGINAL423,expected));
  for(const row of expected.seven_original_products){
    const recordSha=expected.expected_original_dependency_record.products[row.suffix]
      ??expected.expected_original_dependency_record.ir_products[row.suffix];
    check("Original supplier seven-product SHA "+row.suffix,row.sha256===recordSha);
  }
  for(const row of foundation.expected_products){
    const sha=foundation.original_dependency_record.products[row.suffix]
      ??foundation.original_dependency_record.ir_products[row.suffix];
    check("Original Foundation seven-product SHA "+row.suffix,row.sha256===sha);
  }
  check("Full current Foundation comparison before product plan",
    supplier.includes('for row in FOUNDATION["expected_products"]')
    &&supplier.includes('len(products) == 7')
    &&supplier.includes('key == FOUNDATION["expected_accepted_key"]')
    &&supplier.includes('compiler_version_observation == FOUNDATION["expected_compiler_version"]')
    &&supplier.includes('c.git_blob(toolchain_raw) == FOUNDATION["expected_toolchain_file_git_blob"]'));
  check("Partial genuine ledger membership observed without insertion",
    supplier.includes('not present or ledger[FOUNDATION["module"]] == key')
    &&supplier.includes('not present or old_ledger[SUPPLIER["module"]] == key')
    &&supplier.includes('"ledger_mutations": 0'));
  check("Whole ZIP and all seven selected raw identities required",
    supplier.includes('c.check_record(raw, expected, "Published original423 ZIP")')
    &&supplier.includes('set(wanted) == set(c.build_paths(SUPPLIER["module"]))')
    &&supplier.includes('c.check_record(data, expected_product, name)'));
  check("ZIP duplicate/path/type/inflate guards",supplier.includes('name not in seen')
    &&supplier.includes('c._relative(name[:-1] if info.is_dir() else name)')
    &&supplier.includes('not stat.S_ISLNK(mode)')
    &&supplier.includes('total <= MAX_BUNDLE_UNCOMPRESSED'));
  check("Raw trace, key, existing destination and ledger checked",supplier.includes('products[stem + ".trace"] == c.regular_bytes(')
    &&supplier.includes('key == expected_key')
    &&supplier.includes('current == data')
    &&supplier.includes('c.regular_bytes(root, LEDGER) == foundation["ledger_raw"]'));
  check("Read-only output explicitly cannot authorize restoration",
    supplier.includes('"installation_authorized": False')
    &&supplier.includes('"current_parent_authentication": None')
    &&supplier.includes('raise RuntimeError("Read-only library only; original239 runtime admission is unbound")'));
  check("Budget data exact to unchanged parent manifest",same(maps.RESOURCE_LIMITS,JSON.parse(input.builder_input.parent_manifest).resource_limits)
    &&maps.RESOURCE_LIMITS.restore_wall_seconds===300&&maps.RESOURCE_LIMITS.native_wall_seconds===1800
    &&maps.RESOURCE_LIMITS.imported_audit_wall_seconds===900&&maps.RESOURCE_LIMITS.audit_file_wall_seconds===60
    &&maps.RESOURCE_LIMITS.virtual_memory_kib===8388608&&maps.RESOURCE_LIMITS.lean_num_threads===1);
  return {schema:"p196-inactive-native-nine-author-source-checks-v1",
    status:checks.every(x=>x.pass)?"PASS":"FAIL",passed:checks.filter(x=>x.pass).length,total:checks.length,
    checks,execution:{javascript_source_checks:true,python:false,controller:false,lean:false,provider:false,archive:false,binary:false,ref:false},
    runtime_ready:false};
}
