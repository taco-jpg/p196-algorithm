function bindPositiveRepair2DonorAcceptance(input,records,H){
 const s=JSON.parse(JSON.stringify(input)),f=s.files,o=s.objects,c=s.config;
 if(records.operations.data.reviewed_commit!==c.donor.commit||records.decoder.data.reviewed_commit!==c.donor.commit||records.Root.data.subject.commit!==c.donor.commit)throw Error("Exact accepted immediate donor subject");
 const count=records.operations.data.current_checks.passed,rootCount=records.Root.data.checks.Root_current;
 if(count!==961||rootCount!==272||records.Root.data.checks.failed!==0)throw Error("Exact adopted donor result");
 const changed=[];
 function bind(x){if(Array.isArray(x))return x.map(bind);if(!x||typeof x!=="object")return x;const y={};for(const[k,v]of Object.entries(x)){if(k==="accepted_current_checks"&&v===null)y[k]=count;else if(k==="Root_current_checks"&&v===null)y[k]=rootCount;else if(k==="adopted_donor_operations_checks"&&v===null)y[k]=count;else if(k==="adopted_donor_Root_controls"&&v===null)y[k]=rootCount;else y[k]=bind(v);}return y;}
 function put(path,data){const raw=JSON.stringify(data,null,2)+"\n",pin=H.pinText(raw);if(f[path]&&f[path].pin.git_blob!==pin.git_blob)changed.push({path,before:f[path].pin,after:pin,kind:"accepted donor record metadata and dependent identity"});o[path]=data;f[path]={raw,pin};}
 s.config=bind(c);s.lineage=bind(s.lineage);
 for(const[path,obj]of Object.entries(o)){const next=bind(obj);if(JSON.stringify(next)!==JSON.stringify(obj))put(path,next);}
 const contract=o["owned_decoder/binding_contract.json"],plan=o["plan.json"],oldPlanPin=input.files["plan.json"].pin;
 plan.owned_decoder_contract_sha256=f["owned_decoder/binding_contract.json"].pin.sha256;
 put("plan.json",plan);
 const program="run_first_compile.py",before=f[program].raw,from=oldPlanPin.sha256,to=f["plan.json"].pin.sha256;
 if(from!==to){if(before.split(from).length!==2)throw Error("Unique current plan pin");const at=before.indexOf(from),next=before.slice(0,at)+to+before.slice(at+from.length);if(next.slice(0,at)+from+next.slice(at+to.length)!==before)throw Error("Exact coordinator inverse");const pin=H.pinText(next);const der=s.derivations.find(x=>x.path===program);der.operations.push({label:"complete exact donor adoption record pins before final freeze",from,to,count:1,result_offsets:[at],before:f[program].pin,after:pin});der.result=pin;f[program]={raw:next,pin};}
 for(const[k,path]of Object.entries(s.digest_paths))if(k in s.required_operations_fields)s.required_operations_fields[k]=f[path].pin.sha256;
 s.required_operations_fields.plan_sha256=f["plan.json"].pin.sha256;s.required_operations_fields.coordinator_sha256=f[program].pin.sha256;
 s.required_decoder_fields.plan_sha256=f["plan.json"].pin.sha256;s.required_decoder_fields.contract_sha256=f["owned_decoder/binding_contract.json"].pin.sha256;s.required_decoder_fields.contract_bytes=f["owned_decoder/binding_contract.json"].pin.bytes;
 const named=o["metadata/named_dispatch_fields.json"];named.bindings=named.bindings.map(x=>({...x,identity:x.path==="source_manifest.json"?null:f[x.path].pin}));put("metadata/named_dispatch_fields.json",named);
 const dispatch=o["activation_dispatch_contract.json"];dispatch.bindings=named.bindings;put("activation_dispatch_contract.json",dispatch);
 const adoption={schema:"p196.positive_isolation26.repair2.exact_donor_acceptance_binding.v1",status:"ACCEPTED_DONOR_OPERATIONS_AND_DECODER_ADOPTED_WITHOUT_REPLAY",subject:c.donor.commit,peer:{commit:c.donor.accepted_operations,operations:records.operations.pin,decoder:records.decoder.pin,checks:count},Root:{commit:c.donor.Root_adoption,record:records.Root.pin,checks:rootCount},current_fields_changed:changed,old_source_or_operations_validators_replayed:0,subject_programs_executed:0};
 put("metadata/exact_donor_acceptance.json",adoption);
 s.donor_binding_delta=adoption;return s;
}
return bindPositiveRepair2DonorAcceptance;