function buildConcrete21Repair1Programs(C,O,I,S,H) {
  const F=S.files,R=S.raw, pin=s=>H.pinText(s),json=v=>JSON.stringify(v,null,2)+'\n';
  const records=[];
  function put(p,s){R[p]=s;F[p]={path:p,mode:'100644',...pin(s)};}
  function editState(p){
    let value=O[p];const operations=[];
    function edit(before,after,label,required=true){
      const count=value.split(before).length-1;
      if(count===0){if(required)throw Error('Missing literal: '+p+' '+label);return;}
      value=value.split(before).join(after);
      operations.push({label,before,after,occurrences:count});
    }
    function common(){
      edit(C.donor_prefix,C.prefix,'owned package',false);
      edit(C.old_runtime,C.runtime,'fresh runtime',false);
      edit(C.old_staging,C.staging,'fresh staging',false);
      edit('candidate110-concrete21-first-compile','candidate110-concrete21-bool-projection-repair1-compile','fresh branch/workflow',false);
      edit('p196-candidate110-concrete21-checkpoint-owned-original-compile-official-stdout-v1',C.protocol,'new protocol',false);
    }
    function finish(){
      put(p,value);let inverse=value;
      for(const op of operations.slice().reverse()){
        const count=inverse.split(op.after).length-1;
        if(count!==op.occurrences)throw Error('Ambiguous inverse: '+p+' '+op.label);
        inverse=inverse.split(op.after).join(op.before);
      }
      if(inverse!==O[p])throw Error('Inverse mismatch: '+p);
      records.push({path:p,parent:pin(O[p]),current:pin(value),operations,
        operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.occurrences,0),
        exact_forward:true,exact_inverse:true,subject_evaluations:0});
    }
    return {edit,common,finish};
  }
  const op=JSON.parse(O['plan.json']),target=S.target,n=S.counts;
  let d=editState('compile_source/harness/compile_new_module.py');d.common();
  d.edit(op.execution_inputs_sha256,F['compile_source/harness/execution_inputs.json'].sha256,'current complete input digest');
  d.edit('int("51")','int("'+n.protected_paths+'")','complete input count');d.finish();
  const contract=JSON.parse(O['compile_source/first_compile_contract.json']);
  Object.assign(contract,{status:C.contract_status,source_boundary_commit:C.source_commit,
    source_sha256:target.sha256,source_git_blob:target.git_blob,source_bytes:target.bytes,
    source_review_sha256:I.source_API.sha256,source_review_status:C.source_API_status,
    source_Root_API_adoption_sha256:I.current_Root_API.sha256,source_Root_API_commit:C.Root_API_commit,
    source_review_commit:C.independent_API_commit,protected_paths:n.protected_paths,
    prospective_compile_protection_entries:n.compile_protections,
    harness_sha256:F['compile_source/harness/compile_new_module.py'].sha256,
    execution_inputs_sha256:F['compile_source/harness/execution_inputs.json'].sha256,
    endpoint_plan_sha256:F['compile_source/harness/endpoint_plan.json'].sha256,
    requirements_sha256:F['requirements.json'].sha256,
    prior_failed_source_preserved:true,prior_original_scopes_closed:true,
    material_source_repair_sha256:I.source_delta.sha256});
  put('compile_source/first_compile_contract.json',json(contract));
  d=editState('install_new_source.py');d.common();
  d.edit(op.compile_contract_sha256,F['compile_source/first_compile_contract.json'].sha256,'current compile contract digest');
  d.edit(JSON.parse(O['compile_source/first_compile_contract.json']).status,C.contract_status,'current compile contract status');
  d.edit(op.compile_preparation_commit,C.source_commit,'material source boundary');
  d.edit('PASS_CANDIDATE110_CONCRETE21_CHECKPOINT_SOURCE_API',C.source_API_status,'independent material source API');
  d.edit("int('51')","int('"+n.protected_paths+"')",'current protected count');
  d.edit(op.source_sha256,target.sha256,'current source digest');d.finish();
  d=editState('restore_inputs.py');d.common();
  d.edit(op.requirements_sha256,F['requirements.json'].sha256,'current requirements and origin');
  d.edit(op.checkout_payload_index_sha256,F['checkout_payload_index.json'].sha256,'current checkout index');
  d.edit("CHECKOUT_INDEX_BYTES = int('6019')","CHECKOUT_INDEX_BYTES = int('"+F['checkout_payload_index.json'].bytes+"')",'current index length');
  d.edit(op.checkout_payload_tree,S.index.git_tree,'current checkout tree');
  d.edit("int('30')","int('"+n.checkout_payloads+"')",'checkout count');
  d.edit("int('803857')","int('"+n.checkout_bytes+"')",'checkout byte sum');
  d.edit("len(rows) == len({x['path'] for x in rows}) == int('51') and len(contents) == int('51')",
         "len(rows) == len({x['path'] for x in rows}) == int('"+n.protected_paths+"') and len(contents) == int('"+n.distinct_payloads+"')",
         'distinct destination and locator counts');
  d.edit("requirements['required_paths'] == int('51')","requirements['required_paths'] == int('"+n.protected_paths+"')",'current requirements count');d.finish();
  d=editState('official/run_same_object.py');d.common();
  d.edit(op.source_sha256,target.sha256,'current source digest');
  d.edit('SOURCE_BYTES = 21139','SOURCE_BYTES = '+target.bytes,'current source size');
  d.edit("int('51')","int('"+n.protected_paths+"')",'restored protection count');
  d.edit("int('52')","int('"+n.compile_protections+"')",'compile protection count');
  d.edit("int('74')","int('"+n.official_protections+"')",'official protection count');
  d.edit(op.required_review_status,C.required_ops_status,'current operations acceptance status');d.finish();
  d=editState('print_retained_diagnostics.py');d.common();d.finish();
  d=editState('owned_decoder/decode_owned_original.js');d.common();
  d.edit('decodeCandidate110Concrete21CheckpointOwnedCompileAndOfficialDiagnostics',C.decoder_function,'new owned decoder function');d.finish();
  d=editState('workflow.yml.draft');d.common();
  d.edit(C.project+'/concrete_search_checkpoint_0001_novelty_correction',C.source_prefix,'current material source checkout and preservation');
  d.edit('p196-candidate110-concrete21-checkpoint-first-compile-','p196-candidate110-concrete21-checkpoint-bool-projection-repair1-compile-','fresh artifact label');
  d.edit('name: Candidate110Concrete21Checkpoint first compile and same-object verification','name: Candidate110Concrete21Checkpoint Bool-projection repair1 compile and same-object verification','material repair label');d.finish();
  S.program_derivations=records;S.compile_contract=contract;
  return S;
}
return buildConcrete21Repair1Programs;
