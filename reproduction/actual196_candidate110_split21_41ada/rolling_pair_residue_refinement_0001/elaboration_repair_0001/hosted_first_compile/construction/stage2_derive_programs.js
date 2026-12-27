function deriveGeneric16Repair1Programs(state,d,H){
  const f=state.files,C=state.config,O=state.old_config,J=x=>JSON.stringify(x,null,2)+'\n';
  const add=(p,raw,existing=false)=>f[p]={raw,pin:H.pinText(raw),existing};
  function derive(path,extra=[]){
    const original=d[path].raw;let raw=original;const operations=[];
    function replace(before,after,label,required=false){
      if(before===after)return;
      const positions=[];let at=0;while((at=raw.indexOf(before,at))!==-1){positions.push(at);at+=before.length;}
      if(!positions.length){if(required)throw Error('Missing required derivative '+path+' '+label);return;}
      const before_pin=H.pinText(raw);raw=raw.split(before).join(after);
      operations.push({kind:'exact_literal_substitution',label,before,after,count:positions.length,utf16_offsets_before:positions,before_pin,after_pin:H.pinText(raw)});
    }
    if(path!=='official/replay_owned_module.py'){
      for(const [a,b]of state.replacements)replace(a,b,'repair1 current path, status or immutable source/API binding');
      for(const op of extra)replace(...op);
    }
    let inverse=raw;
    for(const op of [...operations].reverse()){
      const positions=op.utf16_offsets_before.map((x,j)=>x+j*(op.after.length-op.before.length));
      for(const off of positions.reverse()){if(inverse.slice(off,off+op.after.length)!==op.after)throw Error('Inverse span mismatch '+path);inverse=inverse.slice(0,off)+op.before+inverse.slice(off+op.after.length);}
    }
    if(inverse!==original)throw Error('Inverse byte mismatch '+path);
    add(path,raw,path==='official/replay_owned_module.py');
    const record={schema:'p196.generic16.repair1.current_program_derivative.v1',source_path:path,donor_commit:C.donor_commit,donor_pin:d[path].pin,current_pin:f[path].pin,operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.count,0),operations,inverse_exact:true,subject_program_evaluated:false};
    state.derivations[path]=record;add('derivations/'+path.replaceAll('/','__')+'.json',J(record));
  }
  derive('require_actual_dependencies.py',[
    ['== 6528','== 6568','exact repaired source size',true],
    ["root_review['source_status'] == 'UNCOMPILED'","root_review['source_status'] == 'UNCOMPILED_SINGLE_SITE_ELABORATION_REPAIR'",'actual current Root API source-status selector',true]
  ]);
  derive('restore_inputs.py',[
    [d['requirements.json'].pin.sha256,f['requirements.json'].pin.sha256,'current requirements digest',true],
    [d['checkout_payload_index.json'].pin.sha256,f['checkout_payload_index.json'].pin.sha256,'current checkout index digest',true],
    ['CHECKOUT_INDEX_BYTES = '+d['checkout_payload_index.json'].pin.bytes,'CHECKOUT_INDEX_BYTES = '+f['checkout_payload_index.json'].pin.bytes,'exact checkout index length',true],
    ["CHECKOUT_TREE = '"+O.checkout.tree+"'","CHECKOUT_TREE = '"+C.checkout.tree+"'",'exact current checkout tree',true],
    ['== '+O.checkout.bytes,'== '+C.checkout.bytes,'exact current checkout payload sum',true]
  ]);
  derive('compile_source/harness/compile_new_module.py',[
    [d['compile_source/harness/execution_inputs.json'].pin.sha256,f['compile_source/harness/execution_inputs.json'].pin.sha256,'exact current protected-input digest',true]
  ]);
  derive('official/run_same_object.py',[
    ['SOURCE_BYTES = 6528','SOURCE_BYTES = 6568','exact repaired source size',true]
  ]);
  derive('official/replay_owned_module.py');
  derive('workflow.yml.draft',[
    ['group: research-41ada-rolling-pair-residue-memory-0001-first-compile','group: research-41ada-rolling-pair-residue-memory-0001-elaboration-repair1-compile','fresh concurrency group',true],
    ['name: RollingPairResidueMemory0001 first compile and same-object verification','name: RollingPairResidueMemory0001 repair1 compile and same-object verification','current workflow title',true]
  ]);
  derive('print_retained_diagnostics.py');
  derive('owned_decoder/decode_owned_original.js');
  state.files=f;return state;
}