function derivePersistentPrefixRepair1Programs(state,d,H) {
 const f=state.files,C=state.config,J=v=>JSON.stringify(v,null,2)+'\n';
 const mapString=x=>state.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 function add(path,raw,existing=false){f[path]={raw,pin:H.pinText(raw),existing};return f[path].pin;}
 function derive(path,extra=[],unchanged=false) {
  let raw=d[path].raw;const original=raw,ops=[];
  function replace(before,after,label,required=false) {
   if(before===after)return;
   const count=raw.split(before).length-1;if(!count){if(required)throw Error('Missing current derivative span '+path+': '+label);return;}
   const bp=H.pinText(raw),positions=[];let pos=0;while((pos=raw.indexOf(before,pos))!==-1){positions.push(pos);pos+=before.length;}
   raw=raw.split(before).join(after);ops.push({kind:'exact_literal_substitution',label,before,after,count,utf16_offsets_before:positions,before_pin:bp,after_pin:H.pinText(raw)});
  }
  if(!unchanged){for(const [a,b]of state.replacements)replace(a,b,'current repair1 source, API, path or stage identity');for(const op of extra)replace(...op);}
  let inv=raw;
  for(const op of [...ops].reverse()){let delta=0;const offsets=[];for(const off of op.utf16_offsets_before){const at=off+delta;if(inv.slice(at,at+op.after.length)!==op.after)throw Error('Inverse position differs '+path);offsets.push(at);delta+=op.after.length-op.before.length;}for(const at of offsets.reverse())inv=inv.slice(0,at)+op.before+inv.slice(at+op.after.length);}
  if(inv!==original)throw Error('Inverse byte mismatch '+path);
  const pin=add(path,raw,unchanged),rec={schema:'p196.exact_current_program_derivative.v1',source_path:path,donor_commit:C.donor_commit,donor_pin:d[path].pin,current_pin:pin,operation_count:ops.length,substitutions:ops.reduce((n,x)=>n+x.count,0),operations:ops,inverse_exact:true,subject_program_evaluated:false};
  state.derivations[path]=rec;add('derivations/'+path.replaceAll('/','__')+'.json',J(rec));
 }
 const g=d['require_actual_dependencies.py'].raw;
 const firstStart=g.indexOf("    need(contracts['schema']");
 const firstEnd=g.indexOf("    for key, expected in contracts['source_api']",firstStart);
 const peerBefore=mapString(g.slice(firstStart,firstEnd));
 const peerAfter=[
 "    need(contracts['schema'] == 'p196-persistent-prefix-register-0001-acceptance-contracts-v1' and",
 "         contracts['source_api']['required_status'] == source_review['status'] ==",
 "         'PASS_PERSISTENT_PREFIX_REGISTER_TWO_SITE_REPAIR1_SOURCE_API' and",
 "         contracts['source_api']['target_selector'] == binding['source_api_target_selector'] == '$' and",
 "         source_review['reviewed_commit'] == plan['compile_preparation_commit'] and",
 "         source_review['canonical_module'] == MODULE and",
 "         source_review['source']['sha256'] == plan['source_sha256'] and",
 "         source_review['source']['bytes'] == plan['source_bytes'] and",
 "         source_review['source']['git_blob'] == plan['source_git_blob'] and",
 "         source_review['source_status'] == 'UNCOMPILED' and",
 "         source_review['target_compiled'] is False and source_review['full_kernel_acceptance'] is False and",
 "         source_review['material_source_edit_count'] == 2 and",
 "         source_review['all_declaration_headers_unchanged'] is True and",
 "         source_review['all_definitions_unchanged'] is True and source_review['imports_unchanged'] is True and",
 "         source_review['ordered_endpoints'] == plan['endpoints'] and source_review['endpoint_count'] == 5 and",
 "         source_review['accepted_dependencies'] == 13 and source_review['complete_target_closure'] == 14 and",
 "         all(value is None for value in source_review['actual'].values()),",
 "         'Exact direct two-site repair source/API record; future actual identities remain unbound')",
 ""
 ].join('\n');
 const rootStart=g.indexOf("    need(root_review['source_commit']");
 const rootEnd=g.indexOf("    need(verification['schema']",rootStart);
 const rootBefore=mapString(g.slice(rootStart,rootEnd));
 const rootAfter=[
 "    need(root_review['source_commit'] == plan['compile_preparation_commit'] and",
 "         root_review['source']['sha256'] == plan['source_sha256'] and",
 "         root_review['status'] == 'PASS_PERSISTENT_PREFIX_REGISTER_TWO_SITE_REPAIR1_SOURCE_API' and",
 "         root_review['canonical_module'] == MODULE and root_review['source']['bytes'] == plan['source_bytes'] and",
 "         root_review['source']['git_blob'] == plan['source_git_blob'] and",
 "         root_review['independent_review']['commit'] == plan['source_api_review_commit'] and",
 "         root_review['independent_review']['record']['sha256'] == plan['source_api_review_sha256'] and",
 "         root_review['independent_review']['record']['git_blob'] == source_review_identity['git_blob'] and",
 "         root_review['independent_review']['record']['bytes'] == source_review_identity['bytes'] and",
 "         root_review['source_status'] == 'UNCOMPILED' and root_review['actual']['object'] is None and",
 "         all(value is None for value in root_review['actual'].values()) and",
 "         root_review['ordered_endpoints'] == plan['endpoints'] and root_review['endpoint_count'] == 5 and",
 "         root_review['material_source_edit_count'] == 2 and root_review['all_23_declaration_headers_unchanged'] is True and",
 "         root_review['all_10_definitions_unchanged'] is True and root_review['imports_unchanged'] is True and",
 "         root_review['accepted_dependencies'] == 13 and root_review['target_closure'] == 14 and",
 "         type(root_review['compiler_calls']) is int and root_review['compiler_calls'] == 0 and",
 "         root_review['full_kernel_acceptance'] is False,",
 "         'Genuine current two-site repair Root adoption without a preexisting target object')",
 ""
 ].join('\n');
 derive('require_actual_dependencies.py',[
  ['== 7372','== '+C.source.bytes,'exact repaired source bytes',true],
  [peerBefore,peerAfter,'direct independent repair API schema replaces aggregate donor selector',true],
  [rootBefore,rootAfter,'direct current Root repair API schema and exact independent record',true]
 ]);
 const ix=f['checkout_payload_index.json'].pin,oldix=JSON.parse(d['checkout_payload_index.json'].raw);
 derive('restore_inputs.py',[
  [d['requirements.json'].pin.sha256,f['requirements.json'].pin.sha256,'current restoration requirements',true],
  [d['checkout_payload_index.json'].pin.sha256,ix.sha256,'current checkout index digest',true],
  ['CHECKOUT_INDEX_BYTES = '+d['checkout_payload_index.json'].pin.bytes,'CHECKOUT_INDEX_BYTES = '+ix.bytes,'current checkout index size',true],
  ["CHECKOUT_TREE = '"+oldix.git_tree+"'","CHECKOUT_TREE = '"+C.checkout.tree+"'",'current exact checkout tree',true],
  ['== '+oldix.total_payload_bytes,'== '+C.checkout.bytes,'current checkout byte total',true]
 ]);
 derive('compile_source/harness/compile_new_module.py',[
  [d['compile_source/harness/execution_inputs.json'].pin.sha256,f['compile_source/harness/execution_inputs.json'].pin.sha256,'current protected input contract',true]
 ]);
 derive('official/run_same_object.py',[
  ['SOURCE_BYTES = 7372','SOURCE_BYTES = '+C.source.bytes,'exact repaired source size',true]
 ]);
 derive('official/replay_owned_module.py',[],true);
 derive('workflow.yml.draft',[
  ['name: PersistentPrefixRegister0001 first compile and same-object verification','name: PersistentPrefixRegister0001 elaboration repair1 compile and same-object verification','current workflow display name',true]
 ]);
 derive('print_retained_diagnostics.py');
 derive('owned_decoder/decode_owned_original.js');
 for(const path of ['download_bootstrap_artifacts.py','restore_runtime_portable.py']){
  f[path]={...d[path],existing:true};f['helpers/'+path]={...d['helpers/'+path],existing:true};
 }
 state.files=f;return state;
}