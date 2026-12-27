function buildConcrete21Repair1DependencyGuard(C,O,I,S,H,history) {
  const path='require_actual_dependencies.py',original=O[path],ops=[];
  let value=original;
  const pin=s=>H.pinText(s), compact=v=>JSON.stringify(v);
  function edit(before,after,label){
    const count=value.split(before).length-1;
    if(count!==1)throw Error('Guard edit must have one exact site: '+label+' '+count);
    value=value.replace(before,after);ops.push({label,before,after,occurrences:1});
  }
  function constant(name,data){
    const old=value.split('\n').find(x=>x.startsWith(name+' = json.loads('));
    if(!old)throw Error('Missing guard constant '+name);
    edit(old,name+' = json.loads('+JSON.stringify(compact(data))+')','current '+name);
  }
  const descriptor=p=>({path:p,bytes:S.files[p].bytes,sha256:S.files[p].sha256,git_blob:S.files[p].git_blob});
  constant('SOURCE_PIN',S.target);constant('SOURCE_COMMIT',C.source_commit);
  constant('SOURCE_API',descriptor('compile_source/independent_source_API_review.json'));
  constant('ROOT_API',descriptor('reference/current_source_Root_API_adoption.json'));
  constant('SOURCE_API_COMMIT',C.independent_API_commit);
  constant('SOURCE_API_EXPECTED',JSON.parse(I.source_API.raw));
  constant('RESTORATION_EVIDENCE',S.evidence.evidence);
  constant('RUNTIME_DIRECTORY',C.runtime);constant('COUNTS',S.counts);
  const additions={
    ROOT_API_COMMIT:C.Root_API_commit,ROOT_API_EXPECTED:JSON.parse(I.current_Root_API.raw),
    PRIOR_FAILURE:descriptor('reference/prior_failed_compile/verification.json'),
    PRIOR_RECEIPT:descriptor('reference/prior_failed_compile/receipt.json'),
    PRIOR_LOG:descriptor('reference/prior_failed_compile/compiler.log'),
    PRIOR_SOURCE:descriptor('reference/prior_failed_compile/source.lean'),
    PRIOR_REQUIREMENTS:descriptor('history/accepted_parent_packet/requirements.json'),
    MATERIAL_REPAIR:descriptor('reference/material_source_repair.json'),
    PRIOR_FAILURE_EXPECTED:JSON.parse(I.failure.raw)};
  const lines=Object.entries(additions).map(([n,v])=>n+' = json.loads('+JSON.stringify(compact(v))+')').join('\n')+'\n\n';
  edit('def need(value, message):',lines+'def need(value, message):','exact current Root and closed prior-failure bindings');
  const oldAPI=value.slice(value.indexOf('    need(source_api == SOURCE_API_EXPECTED'),value.indexOf('    target = package / relative(SOURCE_PATH)'));
  const newAPI="    need(source_api == SOURCE_API_EXPECTED and root_api == ROOT_API_EXPECTED and\n"+
    "         plan['source_api_review_commit'] == SOURCE_API_COMMIT and\n"+
    "         plan['source_Root_API_commit'] == ROOT_API_COMMIT and\n"+
    "         plan['source_api_review_sha256'] == SOURCE_API['sha256'] and\n"+
    "         plan['source_Root_API_adoption_sha256'] == ROOT_API['sha256'] and\n"+
    "         plan['source_API_roles_alias_one_exact_Root_record'] is False,\n"+
    "         'Distinct genuine current independent source/API review and Root adoption')\n";
  edit(oldAPI,newAPI,'current independent and Root API identity selectors');
  const oldScope=value.slice(value.indexOf("    need(source_api['status']"),value.indexOf("    need(plan['accepted_donor_FULL_sha256']"));
  const newScope="    need(source_api['status'] == '"+C.source_API_status+"' and\n"+
    "         root_api['status'] == 'ACCEPTED_SOURCE_API_UNCOMPILED' and\n"+
    "         source_api['module'] == root_api['module'] == MODULE and\n"+
    "         source_api['reviewed_commit'] == root_api['source_commit'] == SOURCE_COMMIT and\n"+
    "         source_api['source'] == root_api['source'] == SOURCE_PIN and\n"+
    "         source_api['accepted_dependencies'] == root_api['accepted_dependencies'] == 19 and\n"+
    "         source_api['complete_target_closure'] == root_api['complete_target_closure'] == 20 and\n"+
    "         source_api['endpoints'] == root_api['endpoints'] == ENDPOINTS and\n"+
    "         source_api['compiler_calls'] == root_api['compiler_calls'] == 0 and\n"+
    "         source_api['compiled'] is False and root_api['compiled'] is False and\n"+
    "         source_api['full_kernel_acceptance'] is False and root_api['full_kernel_acceptance'] is False and\n"+
    "         source_api['execution_authorized'] is False and\n"+
    "         root_api['independent']['commit'] == SOURCE_API_COMMIT and\n"+
    "         root_api['independent']['record']['sha256'] == SOURCE_API['sha256'],\n"+
    "         'Actual repaired-source API schemas remain distinct from target compilation')\n";
  edit(oldScope,newScope,'exact current source API scope fields');
  edit('def require_dependencies(package, plan):',history+'def require_dependencies(package, plan):','fail-closed material-repair history gate');
  const rq="    requirements = read(package, 'requirements.json', plan['requirements_sha256'])\n";
  edit(rq,rq+"    prior_failure = require_failed_source_history(package, plan, requirements)\n",'run history gate before restoration');
  const tail="            'old_import_compiles': 0, 'old_proof_replays': 0, 'old_validator_invocations': 0,\n";
  edit(tail,"            'prior_failed_scope_closed': prior_failure['closed'],\n"+
    "            'prior_failed_run_id': prior_failure['run_id'],\n"+
    "            'original_paths_preserved': prior_failure['original_paths_preserved'],\n"+tail,'retain history gate result');
  let inverse=value;
  for(const op of ops.slice().reverse()){
    if(inverse.split(op.after).length-1!==1)throw Error('Guard inverse site '+op.label);
    inverse=inverse.replace(op.after,op.before);
  }
  if(inverse!==original)throw Error('Guard exact inverse mismatch');
  S.raw[path]=value;S.files[path]={path,mode:'100644',...pin(value)};
  S.program_derivations.push({path,parent:pin(original),current:pin(value),operations:ops,
    operation_count:ops.length,substitutions:ops.length,exact_forward:true,exact_inverse:true,subject_evaluations:0});
  return S;
}
return buildConcrete21Repair1DependencyGuard;
