return function reviewSourceMetadata(input,H) {
  const checks=[];
  const canonical=x=>JSON.stringify(H.canonical(x));
  const equal=(label,a,b)=>checks.push({label,passed:canonical(a)===canonical(b),actual:a,expected:b});
  const truth=(label,value)=>checks.push({label,passed:value===true});
  const source=input.source, inv=input.inventory, base=input.baseInventory;
  equal("source identity",H.identity(source),input.sourceIdentity);
  equal("prospective module count",inv.modules.length,89);
  equal("base preserved count",base.modules.length,86);
  equal("source import list",source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),inv.direct_p196_imports);
  const rows=new Map(inv.modules.map(r=>[r.module,r]));
  equal("unique import rows",rows.size,89);
  for(const original of base.modules) {
    const actual=rows.get(original.module);
    equal("exact original dependency row "+original.module,actual,original);
    truth("original source hash "+original.module,/^[a-f0-9]{64}$/.test(original.source_sha256));
    truth("original object hash "+original.module,/^[a-f0-9]{64}$/.test(original.object_sha256));
    truth("original source size "+original.module,Number.isInteger(original.source_bytes)&&original.source_bytes>0);
    truth("original object size "+original.module,Number.isInteger(original.object_bytes)&&original.object_bytes>0);
  }
  const seen=new Set(), absent=[];
  function visit(name) {
    if(seen.has(name))return;
    seen.add(name);
    const row=rows.get(name);
    if(!row){absent.push(name);return;}
    for(const dep of row.direct_p196_imports||[])visit(dep);
  }
  for(const name of inv.direct_p196_imports)visit(name);
  equal("all imports resolved",absent,[]);
  equal("exact graph import count",seen.size,89);
  equal("exact total closure",seen.size+1,90);
  equal("all inventory rows reachable",inv.modules.filter(r=>!seen.has(r.module)).map(r=>r.module),[]);
  equal("accepted source object pairs",inv.modules.filter(r=>r.object_sha256&&r.object_bytes).length,87);
  equal("pending target count",inv.pending_import_modules.length,1);
  equal("missing old carrier count",inv.missing_original_object_carriers.length,1);
  const pool=rows.get("P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileExistingPoolKeyBridge");
  const rule=rows.get("P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules");
  for(const [name,row] of [["pending pool",pool],["accepted rules missing carrier",rule]]) {
    equal(name+" object hash null",row.object_sha256,null);
    equal(name+" object bytes null",row.object_bytes,null);
    equal(name+" object Git null",row.object_git_blob,null);
  }
  for(const name of ["ClauseSemantics","ClauseRules"]) {
    const module="P196.FoldedDFAMonitor.NativeEncodingCompleteness."+name;
    const row=rows.get(module);
    equal(name+" accepted source hash",input.nativeVerification.source_modules_sha256[module],row.source_sha256);
    equal(name+" accepted key",input.nativeVerification.phases.kernel_replay.accepted_module_keys[module],row.accepted_module_key);
  }
  equal("original NativeCNF report status",input.nativeVerification.status,"passed");
  equal("original NativeCNF build status",input.nativeVerification.phases.build.status,"passed");
  equal("original NativeCNF replay status",input.nativeVerification.phases.kernel_replay.status,"passed");
  equal("original NativeCNF audit status",input.nativeVerification.phases.axioms.status,"passed");
  const names=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)[\s\S]*? := by/gm)];
  equal("two theorem declarations",names.length,2);
  const namespace=source.match(/^namespace (.+)$/m)[1];
  for(let k=0;k<names.length;k++) {
    equal("endpoint name "+k,input.endpointPlan.endpoints[k].name,names[k][1]);
    equal("qualified endpoint "+k,input.endpointPlan.endpoints[k].qualified_name,namespace+"."+names[k][1]);
    equal("endpoint statement "+k,input.endpointPlan.endpoints[k].full_type,names[k][0].slice(0,-" := by".length));
  }
  equal("requested axiom audit names",[...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names.map(m=>m[1]));
  for(const pattern of [/\bsorry\b/,/\badmit\b/,/^axiom\s/m,/unsafe\s+def/,/native_decide/,/by_contra/,/Function\.Injective/,/congrArg₂/,/Nat\.strong_induction_on/]) truth("no prohibited or unavailable source token "+pattern,!pattern.test(source));
  for(const text of ["(hlabels : PoolLabelAgreement pool label)","(hrows : IncomingProfile.DirectRows M (liftRc rc) last)","(hcuts : CutSupport M rc)","(hcoverage : cnf.relabel label = rules.map NativeCNF.Rule.clause)","NativeCNF.checked_rules_sat M hsafe (liftRc rc) x hnative","physical_clause_is_numeric pool evidence reference pivot","booleanOfDFA_step M a letter.val letter.isLt","label (lookupId pool (physicalKey key)) = originalAtom key"]) truth("retained exact source interface "+text,source.includes(text));
  truth("no expanded CutSupport premise",!source.includes("CutSupport M (liftRc rc)"));
  truth("no global Boolean DFA equality",!source.includes("(booleanOfDFA M).toDFA = M"));
  truth("no changed Rc assignment function",!source.includes("assignExisting"));
  for(const api of input.apiEvidence.exact_parent_source_records) {
    const raw=input.references.find(r=>r.git_blob===api.source.git_blob)?.raw;
    truth("pinned API source present "+api.symbol,typeof raw==="string");
    if(typeof raw==="string") {
      equal("pinned API source identity "+api.symbol,H.identity(raw),api.source);
      truth("exact API substring "+api.symbol,raw.includes(api.snippet));
      equal("API snippet hash "+api.symbol,H.digest256(api.snippet),api.snippet_sha256);
    }
  }
  for(const file of input.files) equal("packet bytes "+file.path,H.identity(file.raw),{sha256:file.sha256,bytes:file.bytes,git_blob:file.git_blob});
  equal("source-only contract",input.contract.status,"UNCOMPILED_SOURCE_ONLY");
  equal("execution not authorized",input.contract.execution_authorized,false);
  for(const name of ["actual_object","actual_compile_receipt","actual_official_receipt","actual_endpoint_audits"])equal("unbound future "+name,input.contract[name],null);
  for(const name of ["compile_calls","checker_calls","proof_calls","original_intake_calls","solver_calls","native_calls"])equal("zero "+name,input.contract[name],0);
  const failed=checks.filter(c=>!c.passed);
  return {schema:"p196-original-pool-assignment-source-metadata-checks-v1",status:failed.length?"SOURCE_METADATA_CHECKS_FAILED":"SOURCE_METADATA_CHECKS_PASSED_UNCOMPILED",checks:checks.length,passed:checks.length-failed.length,failed:failed.length,scope:"Pure text, source-pin and dependency-metadata checks only; no Lean elaboration or mathematical acceptance.",source:input.sourceIdentity,prospective_import_module_count:89,prospective_total_module_closure:90,results:checks};
};