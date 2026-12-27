function correctFocused385Metadata(s,H,finding) {
 const f=s.files,J=x=>JSON.stringify(x,null,2)+'\n',clone=x=>JSON.parse(JSON.stringify(x));
 function add(p,raw){f[p]={raw,pin:H.pinText(raw),existing:false};}
 function json(p,x){add(p,J(x));}
 function preserve(p){f['history/current_metadata_correction_0001/'+p]=clone(f[p]);}
 const changed=[];
 for(const p of [...new Set(finding.changes.map(x=>x[0]))]){preserve(p);const v=JSON.parse(f[p].raw),before=clone(f[p].pin);for(const[path,key,oldVal,newVal]of finding.changes.filter(x=>x[0]===p)){let target=v;const keys=key.split('.');for(const k of keys.slice(0,-1))target=target[k];const k=keys.at(-1);if(target[k]!==oldVal)throw Error('Unexpected old field '+path+'/'+key);target[k]=newVal;}json(p,v);changed.push({path:p,before,after:clone(f[p].pin)});}
 const priorPlan=clone(f['plan.json']);preserve('plan.json');
 const p=JSON.parse(priorPlan.raw);for(const key of ['checkout_transport_contract_sha256','owned_decoder_contract_sha256','stdout_export_contract_sha256'])p[key]=f[s.plan_key_paths[key]].pin.sha256;
 json('plan.json',p);s.plan=p;
 preserve('run_first_compile.py');const before=f['run_first_compile.py'].raw,old=priorPlan.pin.sha256,now=f['plan.json'].pin.sha256,count=before.split(old).length-1;if(count!==1)throw Error('Coordinator plan literal count');
 const at=before.indexOf(old),after=before.replace(old,now),bp=f['run_first_compile.py'].pin;add('run_first_compile.py',after);
 const dr=s.derivations['run_first_compile.py'];dr.operations.push({kind:'exact_literal_substitution',label:'F385-M01 current metadata descriptor propagation into exact plan guard',before:old,after:now,count:1,utf16_offsets_before:[at],before_pin:bp,after_pin:f['run_first_compile.py'].pin});dr.operation_count++;dr.substitutions++;dr.current_pin=f['run_first_compile.py'].pin;dr.inverse_exact=after.replace(now,old)===before;
 json('derivations/run_first_compile.py.json',dr);
 const aggregate=JSON.parse(f['metadata/program_source_derivations.json'].raw);aggregate.programs=s.derivations;aggregate.operations=Object.values(s.derivations).reduce((n,x)=>n+x.operation_count,0);aggregate.substitutions=Object.values(s.derivations).reduce((n,x)=>n+x.substitutions,0);json('metadata/program_source_derivations.json',aggregate);
 for(const pth of ['metadata/named_dispatch_fields.json','activation_dispatch_contract.json']){preserve(pth);const n=JSON.parse(f[pth].raw);for(const row of n.bindings)if(row.path!=='source_manifest.json')row.identity=f[row.path].pin;if(pth.startsWith('metadata/'))n.source=f['run_first_compile.py'].pin;json(pth,n);}
 s.named_bindings=JSON.parse(f['metadata/named_dispatch_fields.json'].raw).bindings;
 for(const row of s.named_bindings)if(row.path!=='source_manifest.json')s.outer_operations_fields[row.field]=f[row.path].pin.sha256;
 Object.assign(s.outer_decoder_fields,{contract_sha256:f['owned_decoder/binding_contract.json'].pin.sha256,contract_bytes:f['owned_decoder/binding_contract.json'].pin.bytes,stdout_export_contract_sha256:f['stdout_export_contract.json'].pin.sha256,plan_sha256:f['plan.json'].pin.sha256});
 json('history/current_metadata_correction_0001/finding.json',finding);
 json('history/current_metadata_correction_0001/resolution.json',{schema:'p196.focused385.current_metadata_correction.v1',finding_id:finding.id,status:'CORRECTED_PENDING_CURRENT_METADATA_REVIEW',changed,nine_descriptive_fields:9,dependent_plan_digest_replacements:3,coordinator_guard_literal_replacements:1,mathematical_source_changed:false,producer_decoder_algorithms_changed:false,old_checks_replayed:0,subject_calls:0});
 s.files=f;return s;
}
