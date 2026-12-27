function repairFocused385ImportReceiptGuards(baseFiles, findingRaw, pinText) {
  const files = {...baseFiles}, changes = [], sourceDeltas = {};
  const historical = "history/peer_guard_correction_C01";
  function write(path, raw) {
    if (baseFiles[path] && baseFiles[path].raw !== raw) {
      const h = historical + "/before/" + path;
      if (!files[h]) files[h] = {...baseFiles[path], existing:true};
    }
    files[path] = {raw, pin:pinText(raw), existing:false};
    if (baseFiles[path] && baseFiles[path].raw !== raw)
      changes.push({path,before:baseFiles[path].pin,after:files[path].pin});
  }
  function replace(path, before, after, label) {
    const raw=files[path].raw, offsets=[];let i=0;
    while((i=raw.indexOf(before,i))>=0){offsets.push(i);i+=before.length;}
    if(offsets.length===0) throw Error("Missing exact literal: "+path+" "+label);
    const out=raw.split(before).join(after);
    if(out.split(after).join(before)!==raw) throw Error("Non-injective current literal delta: "+label);
    write(path,out);
    const op={kind:"exact_literal_substitution",label,before,after,count:offsets.length,
      utf16_offsets_before:offsets,before_pin:pinText(raw),after_pin:pinText(out)};
    return op;
  }
  function pinRefs(path, oldPin, newPin) {
    if(files[path].raw.includes(oldPin.sha256)) replace(path,oldPin.sha256,newPin.sha256,"C01 dependent SHA256");
    if(files[path].raw.includes(oldPin.git_blob)) replace(path,oldPin.git_blob,newPin.git_blob,"C01 dependent Git blob");
    if(oldPin.bytes!==newPin.bytes) throw Error("Core guard correction unexpectedly changed a dependent descriptor size");
  }
  const helper="compile_source/harness/compile_new_module.py";
  sourceDeltas[helper]=[
    replace(helper,"5edbccec052d67dd1c0c115e90d91d0d85ca80afea89e49669f1d71f52bca18f",
      "a9c57c96c90a08467224d66e7cc6180bce6405747e7c6882701c85bc41a5bbb9","C01 exact current accepted-import receipt"),
    replace(helper,"len(rows)!=26","len(rows)!=28","C01 current receipt path count"),
    replace(helper,'len({row["path"] for row in rows})!=26','len({row["path"] for row in rows})!=28',"C01 current unique receipt path count")
  ];
  if(sourceDeltas[helper].some(x=>x.count!==1)) throw Error("Unexpected helper substitution multiplicity");
  const contract="compile_source/first_compile_contract.json";
  pinRefs(contract,baseFiles[helper].pin,files[helper].pin);
  const installer="install_new_source.py";
  sourceDeltas[installer]=[replace(installer,baseFiles[contract].pin.sha256,files[contract].pin.sha256,"C01 current compile contract")];
  const plan="plan.json";
  for(const path of [helper,contract,installer])pinRefs(plan,baseFiles[path].pin,files[path].pin);
  const coordinator="run_first_compile.py";
  sourceDeltas[coordinator]=[replace(coordinator,baseFiles[plan].pin.sha256,files[plan].pin.sha256,"C01 current plan")];
  const dpaths={
    [helper]:"derivations/compile_source__harness__compile_new_module.py.json",
    [installer]:"derivations/install_new_source.py.json",
    [coordinator]:"derivations/run_first_compile.py.json"
  };
  for(const path of Object.keys(sourceDeltas)) {
    const dp=dpaths[path], d=JSON.parse(baseFiles[dp].raw), ops=sourceDeltas[path];
    if(d.current_pin.sha256!==baseFiles[path].pin.sha256)throw Error("Prior derivative endpoint mismatch");
    d.current_pin=files[path].pin;
    d.operation_count+=ops.length;d.substitutions+=ops.reduce((n,x)=>n+x.count,0);
    d.operations.push(...ops);
    d.retained_prior_derivation={commit:"53d096c982d4b857811aabbb4d9a42afcddb52f7",path:dp,...baseFiles[dp].pin,replayed:false};
    d.current_C01_delta_forward_inverse_exact=true;
    write(dp,JSON.stringify(d,null,2)+"\n");
  }
  const summaryPath="metadata/program_source_derivations.json", summary=JSON.parse(baseFiles[summaryPath].raw);
  for(const path of Object.keys(sourceDeltas))summary.programs[path]=JSON.parse(files[dpaths[path]].raw);
  summary.operations+=Object.values(sourceDeltas).reduce((n,ops)=>n+ops.length,0);
  summary.substitutions+=Object.values(sourceDeltas).flat().reduce((n,x)=>n+x.count,0);
  summary.current_C01_delta={programs_changed:3,operations:5,substitutions:5,baseline_commit:"53d096c982d4b857811aabbb4d9a42afcddb52f7",old_comparisons_replayed:0};
  write(summaryPath,JSON.stringify(summary,null,2)+"\n");
  for(const path of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"])
    for(const dependency of [helper,contract,installer,plan,coordinator])
      pinRefs(path,baseFiles[dependency].pin,files[dependency].pin);
  write(historical+"/peer_finding.json",findingRaw);
  return {files,changes,sourceDeltas,historical,core_paths:[helper,contract,installer,plan,coordinator]};
}
