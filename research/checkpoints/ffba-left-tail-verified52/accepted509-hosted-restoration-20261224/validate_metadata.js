function validateMetadata(files,sha256){
  const checks=[];
  const eq=(label,value)=>{checks.push({label,pass:!!value});if(!value)throw Error(label);};
  const bytes=s=>unescape(encodeURIComponent(s)).length;
  const j=p=>JSON.parse(files[p]);
  const c=j("cohort_binding.json"),r=j("recovery_contract.json"),a=j("original_authority.json");
  const old=j("accepted506_core.json"),core=j("accepted509_core.json"),rows=j("restored509_rows.json");
  const report=j("original_acceptance.json"),manifest=j("original37_source_manifest.json");
  const members=j("original506_members.json"),helper=files["restore_native37_objects.py"],adapter=files["intake_reuse509.py"];
  const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
  const same=(x,y)=>JSON.stringify(canonical(x))===JSON.stringify(canonical(y));
  const fields=["module","source_sha256","object_sha256","imports"];
  const projection=x=>Object.fromEntries(fields.map(k=>[k,x[k]]));
  eq("exact preserved core509",sha256(files["accepted509_core.json"])==="dc2715645720d2d9190ddb522d495cc0bafba41105d46e501aa3efd40f5a7730");
  eq("exact prior506",sha256(files["accepted506_core.json"])==="cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57");
  eq("actual acceptance authority",sha256(files["original_acceptance.json"])==="870fcad29d6acb0c5fa5ccf7cddfdb43ff0171eca9587637757981ccfb926ed7"&&report.check_count===4321&&report.new_passes===3&&report.new_endpoint_audits===6);
  eq("actual validator retained unexecuted",sha256(files["original_acceptance_validator.py"])==="84c42d985e2d7a0b4c7e5165934cb795b642a837538b52136dbb2d88c9a9056e");
  eq("509 ordered prefix",same(core.pairs.slice(0,506),old.pairs)&&same(core.pairs.slice(506),r.original_new3));
  eq("core unique509",core.pairs.length===509&&new Set(core.pairs.map(x=>x.module)).size===509);
  for(const [path,pin] of Object.entries(c.evidence_files))eq("config file "+path,typeof files[path]==="string"&&sha256(files[path])===pin.sha256&&bytes(files[path])===pin.bytes);
  for(const [path,pin] of Object.entries(r.input_files))eq("contract input "+path,sha256(files[path])===pin.sha256&&bytes(files[path])===pin.bytes);
  eq("contract source constant",helper.includes('CONTRACT_SHA="'+sha256(files["recovery_contract.json"])+'"'));
  eq("adapter config constant",adapter.includes('CONFIG_SHA="'+sha256(files["cohort_binding.json"])+'"'));
  eq("adapter helper pin",c.restoration_helper_sha256===sha256(helper));
  eq("explicit missing body",a.original_gate.body_available===false&&a.original_gate.body_reconstructed===false&&r.original_gate_body_required===false&&!adapter.includes('"original37/gate.json"'));
  eq("recorded outcome partition",a.original_gate.failed_count===3&&a.original_gate.blocked_count===30&&a.unaccepted_original37_modules.length===33);
  eq("new metadata rows explicitly distinct",a.new_restoration_manifest_is_distinct_from_original_native_checkpoint===true&&a.missing_bodies_are_not_fabricated_or_relabelled===true);
  const available=new Set(old.pairs.map(x=>x.module));
  for(const row of r.original_new3){
    const rel="source_text/"+row.module.replaceAll(".","/")+".lean";
    const target=manifest.targets.find(x=>x.module===row.module);
    eq("original source "+row.module,sha256(files[rel])===row.source_sha256&&bytes(files[rel])===target.source_utf8_bytes);
    const imports=[...files[rel].matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
    eq("exact original imports "+row.module,same(imports,row.imports)&&same(target.imports,row.imports));
    eq("ordered restored dependencies "+row.module,row.imports.every(x=>!x.startsWith("P196.")||available.has(x)));
    available.add(row.module);
  }
  eq("selected original members1012",members.length===1012&&new Set(members.map(x=>x.path)).size===1012);
  eq("old selected bytes285454177",members.reduce((n,x)=>n+x.bytes,0)===285454177);
  const by=new Map(members.map(x=>[x.path,x]));
  for(const row of old.pairs)for(const [kind,ext] of [["source",".lean"],["object",".olean"]]){
    const rel=row.module.replaceAll(".","/")+ext,x=by.get("lean/"+rel);
    eq("prior member "+kind+" "+row.module,!!x&&x.relative===rel&&x.sha256===row[kind+"_sha256"]&&Number.isInteger(x.bytes)&&x.bytes>0&&x.bytes<=16*1024*1024&&/^[0-9a-f]{8}$/.test(x.crc32));
  }
  for(let i=0;i<509;i++){
    const row=rows[i],rel=row.module.replaceAll(".","/");
    eq("restored row "+i,fields.every(k=>same(row[k],core.pairs[i][k]))&&row.source_relative===rel+".lean"&&row.object_relative===rel+".olean");
    eq("row acceptance authority "+i,row.acceptance_authority.kind===(i<506?"ORIGINAL36_ACCEPTED506":"ORIGINAL_NATIVE37_ACCEPTED"));
  }
  const body=s=>s.match(/def limits\(\):[\s\S]*?(?=\ndef |$)/)[0].trim();
  eq("unchanged actual builder limits",body(helper)===body(files["helpers/build.py"]));
  eq("one compile subprocess site",(helper.match(/subprocess\.run\(/g)||[]).length===1&&helper.includes('timeout=1200')&&helper.includes('command=[str(lean),"-j1","-o",str(obj),str(source)]'));
  eq("no checker invocation",!helper.includes('str(checker)')&&!helper.includes('official_kernel_replay'));
  eq("metadata adapter no process/archive API",!adapter.includes("subprocess")&&!adapter.includes("zipfile")&&!adapter.includes("compile_one("));
  eq("separate phase accounting",adapter.includes('"accepted_source_compilations":0')&&adapter.includes('"prior_restoration_accepted_source_compilations":3'));
  eq("directory contract compatibility",adapter.includes("ARTIFACT_ID=None")&&adapter.includes("ARTIFACT_SHA=RECOVERY_CONTRACT_SHA")&&adapter.includes("ARTIFACT_BYTES=None"));
  eq("required signatures",adapter.includes("def prepare(args):")&&adapter.includes("def read_intake(work,intake_sha256):")&&adapter.includes("def intake_fields():")&&adapter.includes("helpers=history_helpers.helpers"));
  return {schema:"p196-native37-restoration-source-data-checks/v1",status:"PASS_SOURCE_DATA_ONLY",checks,check_count:checks.length,python_ast_executed:false,adapter_imports:0,compiler_calls:0,official_replays:0,archive_reads:0,new_acceptances:0};
}
