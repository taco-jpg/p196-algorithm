function deriveRollingCollisionPrograms(state,i,H) {
 const files=state.files,C=state.config,derivations={},J=v=>JSON.stringify(v,null,2)+'\n';
 function add(path,raw,existing=false){files[path]={raw,pin:H.pinText(raw),existing};return files[path].pin;}
 function derive(path,extra=[]) {
   let raw=i[path].raw; const original=raw,ops=[];
   function replace(before,after,label,required=false){
     if(before===after)return;
     const count=raw.split(before).length-1;if(!count){if(required)throw Error('Required derivative span absent: '+path+' '+label);return;}
     const beforePin=H.pinText(raw),positions=[];let pos=0;while((pos=raw.indexOf(before,pos))!==-1){positions.push(pos);pos+=before.length;}
     raw=raw.split(before).join(after);
     ops.push({kind:'exact_literal_substitution',label,before,after,count,utf16_offsets_before:positions,before_pin:beforePin,after_pin:H.pinText(raw)});
   }
   if(path!=='official/replay_owned_module.py'){
     for(const [a,b]of state.replacements)replace(a,b,'current target name/path/source/API identity');
     for(const x of extra)replace(...x);
   }
   let inverse=raw;
   for(const op of [...ops].reverse()){let pos=0,parts=[];for(const off of op.utf16_offsets_before){const adjusted=off+pos; if(inverse.slice(adjusted,adjusted+op.after.length)!==op.after)throw Error('Inverse span mismatch '+path);parts.push(adjusted);pos+=op.after.length-op.before.length;}
     for(const off of parts.reverse())inverse=inverse.slice(0,off)+op.before+inverse.slice(off+op.after.length);
   }
   if(inverse!==original)throw Error('Inverse mismatch '+path);
   const pin=add(path,raw,path==='official/replay_owned_module.py');
   derivations[path]={schema:'p196.exact_current_program_derivative.v1',source_path:path,donor_commit:C.donor_commit,donor_pin:i[path].pin,current_pin:pin,operation_count:ops.length,substitutions:ops.reduce((n,r)=>n+r.count,0),operations:ops,inverse_exact:true,subject_program_evaluated:false};
 }
 const rootBefore="root_review['independent_review']['commit'] == plan['source_api_review_commit'] and\n         root_review['independent_review']['record']['sha'] == plan['source_api_review_sha256'] and\n         root_review['independent_review']['record']['blob'] == source_review_identity['git_blob'] and\n         root_review['independent_review']['record']['bytes'] == source_review_identity['bytes'] and\n         root_review['source_status'] == 'UNCOMPILED' and root_review['actual_object'] is None and";
 const rootAfter="root_review['independent_review_commit'] == plan['source_api_review_commit'] and\n         root_review['independent_review']['sha256'] == plan['source_api_review_sha256'] and\n         root_review['independent_review']['git_blob'] == source_review_identity['git_blob'] and\n         root_review['independent_review']['bytes'] == source_review_identity['bytes'] and\n         root_review['source']['git_blob'] == plan['source_git_blob'] and\n         root_review['source']['bytes'] == plan['source_bytes'] and\n         root_review['source_status'] == 'UNCOMPILED' and root_review['actual']['object'] is None and";
 derive('require_actual_dependencies.py',[
   ['before GuardedHorn restoration','before Rolling collision restoration','current documentation',true],
   ['== 2317','== '+C.source.bytes,'exact target source bytes',true],
   ['PASS_ROLLING_PAIR_RESIDUE_COLLISION_0001_PHYSICAL_SOURCE_API',C.source_API_status,'exact independently accepted source API status',true],
   [rootBefore,rootAfter,'current exact Root adoption field schema',true]
 ]);
 const ix=files['checkout_payload_index.json'].pin,req=files['requirements.json'].pin;
 derive('restore_inputs.py',[
   [i['expected/requirements.json'].pin.sha256,req.sha256,'current restoration requirements digest',true],
   [i['checkout_payload_index.json'].pin.sha256,ix.sha256,'current checkout index digest',true],
   ['CHECKOUT_INDEX_BYTES = 4624','CHECKOUT_INDEX_BYTES = '+ix.bytes,'current checkout index length',true],
   ["CHECKOUT_TREE = '22afff4b7084c7b0a210691aaa876ae3eba8c47c'","CHECKOUT_TREE = '"+C.checkout.tree+"'","current exact checkout tree",true],
   ['== 1240093','== '+C.checkout.bytes,'exact current checkout byte total',true]
 ]);
 derive('compile_source/harness/compile_new_module.py',[
   [i['expected/execution_inputs.json'].pin.sha256,files['compile_source/harness/execution_inputs.json'].pin.sha256,'current protected-input contract digest',true]
 ]);
 const oldNames='["new_negative_chain_checked", "negative_head_rejected", "accepted_positive_requires_separation"]',newNames='['+C.endpoints.map(n=>JSON.stringify(n)).join(', ')+']';
 derive('official/run_same_object.py',[
   ['SOURCE_BYTES = 2317','SOURCE_BYTES = '+C.source.bytes,'exact source size',true],
   [oldNames,newNames,'all seven exact source endpoints',true],
   ["endpoint['endpoint_count'] == 3","endpoint['endpoint_count'] == 7",'current endpoint count',true],
   ["review['endpoint_count'] == 3","review['endpoint_count'] == 7",'review endpoint count',true],
   ['fresh_endpoint_audits=3','fresh_endpoint_audits=7','invocation endpoint audit count',true],
   ["'fresh_endpoint_audits': 3","'fresh_endpoint_audits': 7",'report endpoint audit count',true],
   ['audit three endpoints','audit seven endpoints','current documentation',true],
   ['accepted three endpoint statements','accepted seven endpoint statements','current documentation',true]
 ]);
 derive('official/replay_owned_module.py');
 derive('workflow.yml.draft');
 derive('print_retained_diagnostics.py');
 derive('owned_decoder/decode_owned_original.js');
 for(const [path,d]of Object.entries(derivations))add('derivations/'+path.replaceAll('/','__')+'.json',J(d));
 for(const path of ['download_bootstrap_artifacts.py','restore_runtime_portable.py']){
   const old=i['helpers/'+path];files[path]={...old,existing:true};files['helpers/'+path]={...old,existing:true};
 }
 state.files=files;state.derivations=derivations;return state;
}