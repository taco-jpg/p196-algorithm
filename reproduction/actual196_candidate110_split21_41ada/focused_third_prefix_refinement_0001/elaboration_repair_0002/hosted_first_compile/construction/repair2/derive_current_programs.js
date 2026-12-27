function deriveRepair2(s,d,H,p,extra=[],unchanged=false){
 const f=s.files,J=x=>JSON.stringify(x,null,2)+'\n';let raw=d[p].raw;const original=raw,ops=[];
 function rep(before,after,label,required=false){if(before===after)return;const count=raw.split(before).length-1;if(!count){if(required)throw Error('Missing new derivative '+p+': '+label);return;}const offsets=[];let at=0;while((at=raw.indexOf(before,at))!==-1){offsets.push(at);at+=before.length;}const before_pin=H.pinText(raw);raw=raw.split(before).join(after);ops.push({kind:'exact_literal_substitution',label,before,after,count,utf16_offsets_before:offsets,before_pin,after_pin:H.pinText(raw)});}
 if(!unchanged){for(const[a,b]of s.replacements)rep(a,b,'Current repair2 source, scope or authority identity');for(const op of extra)rep(...op);}
 let inverse=raw;for(const op of [...ops].reverse()){let delta=0;const offsets=op.utf16_offsets_before.map(x=>{const out=x+delta;delta+=op.after.length-op.before.length;return out;});for(const at of offsets.reverse()){if(inverse.slice(at,at+op.after.length)!==op.after)throw Error('New positional inverse span '+p);inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);}}
 if(inverse!==original)throw Error('New positional inverse bytes '+p);
 if(!f['history/repair2_donor_before/'+p])f['history/repair2_donor_before/'+p]={pin:d[p].pin,raw:d[p].raw,existing:true};
 f[p]={raw,pin:H.pinText(raw),existing:unchanged};
 const rec={schema:'p196.focused385.repair2.exact_program_derivative.v1',source_path:p,donor_commit:s.config.donor_commit,donor_pin:d[p].pin,current_pin:f[p].pin,operation_count:ops.length,substitutions:ops.reduce((n,x)=>n+x.count,0),operations:ops,inverse_exact:true,unchanged,subject_program_evaluated:false};
 s.derivations[p]=rec;const rp='derivations/repair2/'+p.replaceAll('/','__')+'.json';f[rp]={raw:J(rec),pin:H.pinText(J(rec)),existing:false};return rec;
}
function buildRepair2Programs(s,d,H){
 const f=s.files,C=s.config,mapString=x=>s.replacements.reduce((v,[a,b])=>v.split(a).join(b),x);
 const g=d['require_actual_dependencies.py'].raw,ps=g.indexOf("    need(contracts['schema']"),pe=g.indexOf("    for key, expected in contracts['source_api']",ps);
 if(ps<0||pe<0)throw Error('Exact current source-API block boundaries');
 const block=[
"    need(contracts['schema'] == 'p196-adaptive-third-prefix-register-0001-acceptance-contracts-v1' and",
"         contracts['source_api']['required_status'] == source_review['status'] ==",
"         'PASS_ADAPTIVE_THIRD_PREFIX_REGISTER_FIN_NORMALIZATION_REPAIR2_SOURCE_API' and",
"         contracts['source_api']['target_selector'] == binding['source_api_target_selector'] == '$' and",
"         source_review['schema'] == 'p196.root.focused385.repair2.source_API.v1' and",
"         source_review['source_commit'] == plan['compile_preparation_commit'] and",
"         source_review['module'] == MODULE and source_review['namespace'] == plan['namespace'] and",
"         source_review['source']['sha256'] == plan['source_sha256'] and",
"         source_review['source']['bytes'] == plan['source_bytes'] and",
"         source_review['source']['git_blob'] == plan['source_git_blob'] and",
"         source_review['proof_status'] == 'UNCOMPILED' and",
"         source_review['full_kernel_acceptance'] is False and",
"         source_review['source_API_roles_alias_one_exact_Root_record'] is True and",
"         source_review['one_actual_authority'] is True and",
"         source_review['direct_imports'] == ['P196.FoldedDFAMonitor.NativeRefinements.PersistentPrefixRegister0001'] and",
"         source_review['endpoints'] == plan['endpoints'] and source_review['endpoint_count'] == 5 and",
"         source_review['accepted_dependency_modules'] == 14 and source_review['target_closure'] == 15 and",
"         type(source_review['compiler_calls']) is int and source_review['compiler_calls'] == 0 and",
"         source_review['P196'] == 'UNRESOLVED',",
"         'Exact current repair2 Root source/API; one authority under two declared aliases; target remains uncompiled')",
""].join('\n');
 deriveRepair2(s,d,H,'require_actual_dependencies.py',[[mapString(g.slice(ps,pe)),block,'Current genuine Root repair2 source/API discriminator and selectors',true],['== 11988','== 12036','Current source byte-size gates',true]]);
 const oi=d['checkout_payload_index.json'].data,ni=f['checkout_payload_index.json'].pin;
 deriveRepair2(s,d,H,'restore_inputs.py',[[d['requirements.json'].pin.sha256,f['requirements.json'].pin.sha256,'Exact current requirements SHA',true],[d['checkout_payload_index.json'].pin.sha256,ni.sha256,'Exact current checkout index SHA',true],['CHECKOUT_INDEX_BYTES = '+d['checkout_payload_index.json'].pin.bytes,'CHECKOUT_INDEX_BYTES = '+ni.bytes,'Exact current checkout index size',true],["CHECKOUT_TREE = '"+oi.git_tree+"'","CHECKOUT_TREE = '"+C.checkout.tree+"'",'Exact current checkout Git tree',true],['== '+oi.total_payload_bytes,'== '+C.checkout.bytes,'Exact current checkout payload sum',true]]);
 deriveRepair2(s,d,H,'compile_source/harness/compile_new_module.py',[[d['accepted_imports.json'].pin.sha256,f['accepted_imports.json'].pin.sha256,'Operative 28-path accepted-import receipt SHA',true],[d['compile_source/harness/execution_inputs.json'].pin.sha256,f['compile_source/harness/execution_inputs.json'].pin.sha256,'Operative 38-path execution-input SHA',true]]);
 deriveRepair2(s,d,H,'official/run_same_object.py',[['SOURCE_BYTES = 11988','SOURCE_BYTES = 12036','Current target byte size',true]]);
 deriveRepair2(s,d,H,'official/replay_owned_module.py',[],true);
 deriveRepair2(s,d,H,'workflow.yml.draft',[['adaptive-third-prefix-register-0001-materialization-repair1','adaptive-third-prefix-register-0001-elaboration-repair2-compile','Distinct repair2 concurrency and artifact scope',true],['materialization repair1 and same-object verification','elaboration repair2 and same-object verification','Current workflow title',true]]);
 deriveRepair2(s,d,H,'print_retained_diagnostics.py');
 deriveRepair2(s,d,H,'owned_decoder/decode_owned_original.js');
 return s;
}