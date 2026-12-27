function completeCheckoutIndexProjection(state,donor,H) {
 const s=JSON.parse(JSON.stringify(state)),f=s.files,o=s.objects,before={},operations=[];
 const paths=["checkout_payload_index.json","checkout_transport_contract.json","restore_inputs.py","plan.json","run_first_compile.py"];
 for(const path of paths)before[path]=JSON.parse(JSON.stringify(f[path]));
 function setJSON(path,value){o[path]=value;const raw=JSON.stringify(value,null,2)+"\n";f[path]={raw,pin:H.pinText(raw)};}
 function substitute(path,label,from,to){const n=f[path].raw.split(from).length-1;if(n!==1)throw Error(label+": "+n);const old=f[path].pin,raw=f[path].raw.replace(from,to);if(raw.replace(to,from)!==f[path].raw)throw Error(label+" inverse");f[path]={raw,pin:H.pinText(raw)};operations.push({path,label,from,to,count:1,before:old,after:f[path].pin});}
 const index={...JSON.parse(donor["checkout_payload_index.json"].raw),...o["checkout_payload_index.json"],repository:"taco-jpg/p196-algorithm",relative_directory:"checkout_payloads",origin_requirements:{path:"requirements.json",bytes:f["requirements.json"].pin.bytes,sha256:f["requirements.json"].pin.sha256},entry_count:s.config.checkout.count,total_payload_bytes:s.config.checkout.bytes,maximum_payload_bytes:s.config.checkout.maximum,direct_content_rows:s.config.checkout.count,direct_content_bytes:s.config.checkout.bytes,requirements_sha256:f["requirements.json"].pin.sha256};
 setJSON("checkout_payload_index.json",index);
 const transport=o["checkout_transport_contract.json"];transport.checkout.index={path:"checkout_payload_index.json",bytes:f["checkout_payload_index.json"].pin.bytes,sha256:f["checkout_payload_index.json"].pin.sha256};setJSON("checkout_transport_contract.json",transport);
 substitute("restore_inputs.py","exact completed checkout-index digest",before["checkout_payload_index.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256);
 substitute("restore_inputs.py","exact completed checkout-index length","CHECKOUT_INDEX_BYTES = "+before["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes);
 const plan=o["plan.json"];plan.checkout_payload_index_sha256=f["checkout_payload_index.json"].pin.sha256;plan.checkout_transport_contract_sha256=f["checkout_transport_contract.json"].pin.sha256;plan.restorer_sha256=f["restore_inputs.py"].pin.sha256;setJSON("plan.json",plan);
 substitute("run_first_compile.py","current plan after checkout-index metadata correction",before["plan.json"].pin.sha256,f["plan.json"].pin.sha256);
 s.checkout_index_projection_correction={status:"PREPUBLICATION_METADATA_OMISSION_RESOLVED",finding:"Initial new checkout index retained entries/tree but omitted inherited repository, relative_directory, origin_requirements, count, sum and maximum fields consumed by the exact restorer. No program was executed.",before,operations,source_program_evaluations:0,old_successful_checks_replayed:0};
 return s;
}
return completeCheckoutIndexProjection;
