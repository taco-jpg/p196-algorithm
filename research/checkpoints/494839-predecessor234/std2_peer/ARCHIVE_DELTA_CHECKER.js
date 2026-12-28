function reviewStdTwoArchiveDelta(files, previous, H) {
  const checks=[],check=(label,ok)=>checks.push({label,pass:!!ok});
  const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
  const same=(a,b)=>stable(a)===stable(b),f=p=>files[p],j=p=>f(p).value||JSON.parse(f(p).text),occ=(t,s)=>t.split(s).length-1;
  const pin=(s,p,l)=>{const a=H.pin(s);for(const k of ["git_blob","bytes","sha256"])check(l+"."+k,a[k]===p[k]);};
  check("previous1297 complete",previous.status==="PASS"&&previous.passed===1297&&previous.failed===0);
  const old=f("controller.py").text,current=f("controller-retain.py").text,delta=j("ARCHIVE_FUNCTION_INVERSE.json"),full=j("ARCHIVE_FULL_INVERSE.json"),api=j("CONTROLLER_RETAIN_API.json"),prior=j("CONTROLLER_API.json"),protocol=j("ARCHIVE_RETENTION_PROTOCOL.json");
  for(const key of ["ARCHIVE_FUNCTION_INVERSE.json","ARCHIVE_FULL_INVERSE.json","CONTROLLER_RETAIN_API.json","ARCHIVE_AUTHOR_COMPARISON.json","ARCHIVE_RETENTION_PROTOCOL.json","controller-retain.py"])pin(f(key).text,f(key).pin,"retained:"+key);
  check("sole whole function delta",delta.operations.length===1);
  pin(old,delta.baseline,"delta baseline");pin(current,delta.current,"delta current");
  const op=delta.operations[0];check("unique old function",occ(old,op.before)===1);check("unique new function",occ(current,op.after)===1);
  check("whole delta forward",old.replace(op.before,op.after)===current);check("whole delta reverse",current.replace(op.after,op.before)===old);
  check("function API exact",api.records.find(x=>x.name==="download_toolchain").after.full===op.after&&prior.records.find(x=>x.name==="download_toolchain").after.full===op.before);
  check("only496 net bytes",H.utf8(current).length-H.utf8(old).length===496);
  check("full seven-operation inverse",full.operations.length===7);
  let fw=f("CONTROLLER_BASELINE").text,rv=current;
  for(const [n,r] of full.operations.entries()){check("full forward unique "+n,occ(fw,r.before)===1);fw=fw.replace(r.before,r.after);}
  for(const [n,r] of [...full.operations].reverse().entries()){check("full reverse unique "+n,occ(rv,r.after)===1);rv=rv.replace(r.after,r.before);}
  check("full forward original/current",fw===current);check("full reverse original/current",rv===f("CONTROLLER_BASELINE").text);
  check("33 current API records",api.records.length===33);
  check("29 original exact API blocks",api.records.filter(x=>x.unchanged).length===29);
  check("four original changes exact",same(api.records.filter(x=>!x.unchanged).map(x=>x.name),["validate_scope","download_toolchain","emit_retained_text","main"]));
  for(const r of api.records){
    const oldRecord=prior.records.find(x=>x.name===r.name);
    check(r.name+" original API before unchanged",same(r.before,oldRecord.before));
    check(r.name+" current block exists once",occ(current,r.after.full)===1);
    check(r.name+" unchanged flag correct",r.unchanged===(r.before.full===r.after.full));
    pin(r.after.full,r.after.pin,r.name+" current API");
    if(r.name!=="download_toolchain")check(r.name+" current delta exact",same(r.after,oldRecord.after));
  }
  const anchor='    record.update(executable=pin_file(lean), version=version_text, version_process=version,\n                  decompression=decompression, unpacked_members=count, unpacked_bytes=unpacked)\n';
  check("complete download/unpack/compiler prefix unchanged",op.before.slice(0,op.before.indexOf(anchor)+anchor.length)===op.after.slice(0,op.after.indexOf(anchor)+anchor.length));
  const tail=op.after.slice(op.after.indexOf(anchor)+anchor.length);
  check("known archive identity before move",tail.includes('require(sha.hexdigest() == "'+protocol.archive_sha256+'"')&&tail.indexOf("require(sha.hexdigest()")<tail.indexOf("archive.rename("));
  check("fresh exact archive destination",tail.includes('retained_archive = output / "'+protocol.retained_filename+'"')&&tail.includes('require(not retained_archive.exists(), "official toolchain retention destination")'));
  check("same archive renamed once",occ(op.after,"archive.rename(retained_archive)")===1&&!tail.includes("open(")&&!tail.includes("copy"));
  check("archive deletion removed",!op.after.includes("archive.unlink()"));
  check("tar cleanup remains exact",op.after.endsWith('    atomic_json(output / "TOOLCHAIN.json", record)\n    tar_path.unlink()\n    return lean, record\n\n'));
  check("retention exact observed bytes/hash",tail.includes('"bytes": total')&&tail.includes('"sha256": sha.hexdigest()')&&tail.includes('"source": "same single official release download"'));
  check("retention receipt after rename",tail.indexOf("archive.rename(")<tail.indexOf('record["retained_archive"]')&&tail.indexOf('record["retained_archive"]')<tail.indexOf('atomic_json(output / "TOOLCHAIN.json"'));
  check("same one release download call",occ(op.after,"build_opener(ReleaseRedirect()).open(")===1&&occ(op.before,"build_opener(ReleaseRedirect()).open(")===1);
  check("same two existing process calls",occ(op.after,"run_process(")===2&&occ(op.before,"run_process(")===2);
  check("same asset identity",op.after.includes('spec["asset_id"] == 250981932')&&op.after.includes('spec["asset_bytes"] == 343842845'));
  check("same900s download bound",op.after.includes('time.monotonic()-begin <= 900'));
  check("same4GiB extraction bound",op.after.includes('unpacked <= 4294967296')&&op.after.includes('count <= 100000'));
  const result=j("ARCHIVE_HISTORY_original_result.json"),auth=j("ARCHIVE_HISTORY_authentication.json"),custody=j("ARCHIVE_HISTORY_published_custody.json");
  for(const [name,p] of Object.entries(protocol.historical_authentication))pin(f("ARCHIVE_HISTORY_"+name+".json").text,p,"historical:"+name);
  check("archive SHA matches prior exact result",result.toolchain.observed_archive_sha256===protocol.archive_sha256);
  check("archive asset matches prior exact result",result.toolchain.asset_id===protocol.asset_id&&result.toolchain.bytes===protocol.archive_bytes);
  check("archive executable matches prior exact result",same(result.toolchain.executable,protocol.executable));
  check("archive version matches prior exact result",result.toolchain.version===protocol.version);
  check("prior source result binding",same(auth.original_result,protocol.historical_authentication.original_result));
  check("published custody authentication binding",same(custody.original_authentication,protocol.historical_authentication.authentication));
  check("protocol fixed scope",same(protocol.source_scope,{new_sources:2,custom_originals:0,total_modules:2,axiom_prints:7,fixture_cases:35}));
  check("protocol no extra query/process",protocol.download_count===1&&protocol.custom_original_payloads===0&&protocol.additional_compiler_or_proof_invocations===0&&protocol.large_archive_git_publication===false);
  check("existing evidence upload covers archive",f("WORKFLOW.yml").text.includes("${{ runner.temp }}/p196-std-two-source-evidence/")&&api.records.find(x=>x.name==="main").after.full.includes('output = Path(os.environ["RUNNER_TEMP"]) / "p196-std-two-source-evidence"'));
  for(const r of j("FIXTURE_API.json").called)check("unchanged fixture actual caller "+r.name,api.records.find(x=>x.name===r.name).after.full===r.full);
  check("all35 fixture bytes unchanged",same(f("tests.py").pin,j("INPUTS.json").tests));
  check("zero-original main unchanged",api.records.find(x=>x.name==="main").after.full===prior.records.find(x=>x.name==="main").after.full);
  return{schema:"p196-std-two-archive-retention-independent-delta-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),checks,prior_checks_reused:1297,executed:{subject_source:false,fixture:false,parser:false,python_ast:false,native:false,archive:false,original_endpoint:false}};
}
