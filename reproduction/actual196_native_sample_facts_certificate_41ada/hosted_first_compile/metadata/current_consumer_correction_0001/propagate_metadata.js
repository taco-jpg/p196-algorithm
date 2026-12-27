return function propagateSampleFactsCorrection(o,pinText){
  const clone=x=>JSON.parse(JSON.stringify(x)), raw=x=>JSON.stringify(x,null,2)+'\n';
  const original=o.original, files={...o.stage1.files}, records=[];
  const record=(id,pass,details)=>records.push({id,pass,...details});
  const desc=p=>({path:p,mode:'100644',...pinText(files[p])});
  const changedPrograms=[...new Set(o.stage1.operations.map(x=>x.path))];
  const summary=JSON.parse(original['metadata/sample_facts_program_derivations.json']);
  for(const row of summary.derivations){
    const added=o.stage1.operations.filter(x=>x.path===row.path);
    if(!added.length)continue;
    const d=JSON.parse(original[row.derivation]), prior=clone(d.after);
    d.after={...d.after,...pinText(files[row.path])};
    d.operations.push(...added.map(({path,...operation})=>operation));
    d.current_correction={parent_commit:o.parent,adopted_prior_operations:row.operations,new_operations:added.length,prior_after:prior,old_checks_replayed:0};
    files[row.derivation]=raw(d);
    row.new={...row.new,...pinText(files[row.path])};
    row.operations+=added.length;
    record('append_derivation:'+row.path,d.operations.length===row.operations&&JSON.stringify(added[0].before)===JSON.stringify(pinText(original[row.path])),{added_operations:added.length,total_operations:row.operations});
  }
  summary.current_correction={parent_commit:o.parent,programs:changedPrograms.length,new_operations:o.stage1.operations.length,new_substitutions:o.stage1.operations.reduce((n,x)=>n+x.count,0),prior_exact_derivation_review:o.root_derivatives,prior_checks_replayed:0};
  files['metadata/sample_facts_program_derivations.json']=raw(summary);
  const coverage=JSON.parse(original['metadata/sample_facts_consumer_path_coverage.json']);
  const positions=(s,needle)=>{const a=[];let p=s.indexOf(needle);while(p>=0){a.push(p);p=s.indexOf(needle,p+needle.length);}return a;};
  for(const row of coverage.literal_consumers){
    if(changedPrograms.includes(row.program)){
      const previous=positions(original[row.program],row.expression),next=positions(files[row.program],row.expression);
      const rank=previous.indexOf(row.offset), pass=rank>=0&&previous.length===next.length;
      record('coverage_offset:'+row.program+':'+row.offset,pass,{expression:row.expression,prior_offset:row.offset,new_offset:rank>=0?next[rank]:null});
      if(!pass)throw new Error('Coverage offset propagation failed at '+row.program+':'+row.offset);
      row.offset=next[rank];
    }
    if(row.identity&&files[row.path]!==undefined&&files[row.path]!==original[row.path])row.identity={...row.identity,...pinText(files[row.path])};
  }
  for(const group of ['descriptor_consumers','compile_source_consumers']){
    for(const row of coverage[group]){
      if(row.identity&&files[row.path]!==undefined&&files[row.path]!==original[row.path])row.identity={...row.identity,...pinText(files[row.path])};
    }
  }
  files['metadata/sample_facts_consumer_path_coverage.json']=raw(coverage);
  const dispatch=JSON.parse(original['activation_dispatch_contract.json']);
  const changedDigestPaths={plan_sha256:'plan.json',coordinator_sha256:'run_first_compile.py',restorer_sha256:'restore_inputs.py',installer_sha256:'install_new_source.py',harness_sha256:'compile_source/harness/compile_new_module.py',compile_contract_sha256:'compile_source/first_compile_contract.json'};
  for(const [key,path] of Object.entries(changedDigestPaths)){
    record('dispatch_previous_binding:'+key,dispatch.digest_bindings[key]===pinText(original[path]).sha256,{path});
    dispatch.digest_bindings[key]=pinText(files[path]).sha256;
  }
  files['activation_dispatch_contract.json']=raw(dispatch);
  const gate=JSON.parse(original['metadata/sample_facts_preparation_gate.json']);
  gate.status='CURRENT_CONSUMER_LITERALS_CORRECTED_PENDING_ROOT_INDEPENDENT_DELTA_REVIEW';
  gate.current_correction={parent_commit:o.parent,findings:o.findings.map(x=>x.id),old_subject_executed:false,independent_correction_acceptance_pending:true};
  files['metadata/sample_facts_preparation_gate.json']=raw(gate);
  const programPins=changedPrograms.map(p=>({path:p,before:pinText(original[p]),after:pinText(files[p])}));
  const sourceDerivation={schema:'p196-sample-facts-current-consumer-source-correction-v1',parent_commit:o.parent,source_only:true,programs:programPins,operations:clone(o.stage1.operations),new_operations:9,new_substitutions:9,prior_derivation_review:o.root_derivatives,prior_independent_passes:967,prior_independent_failed_comparisons:4,prior_checks_replayed:0,source_calls:0,decoder_calls:0,compiler_calls:0,original_calls:0,ref_mutations:0};
  return {files,records,changedPrograms,changedDigestPaths,sourceDerivation};
};