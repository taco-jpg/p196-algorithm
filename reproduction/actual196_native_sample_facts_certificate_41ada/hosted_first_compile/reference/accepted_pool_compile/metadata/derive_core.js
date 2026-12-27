function deriveCore(I,F,H,N,createTools){
const t=createTools(I,F,H,N),{C,donor,pin,put,editor}=t;
let e=editor('compile_source/harness/compile_new_module.py');e.names();
e.replace('!=180','!=64',2);e.replace('!=90','!=32');e.replace('!=91','!=33');e.replace('!=201','!='+N.protectedPaths);
e.replace(H.identity(donor['accepted_imports.json']).sha256,pin('accepted_imports.json').sha256,1);
e.replace(H.identity(donor['compile_source/harness/execution_inputs.json']).sha256,pin('compile_source/harness/execution_inputs.json').sha256,1);
e.replace('signed capture import scope','pool transport import scope',1);e.replace('signed capture protection count','pool transport protection count',1);e.finish();
const contract=JSON.parse(donor['compile_source/first_compile_contract.json']);
const renamed=JSON.parse(JSON.stringify(contract).split('native-signed-capture-semantics').join(C.dash).split('NativeSignedCaptureSemantics').join(C.name).split('NATIVE_SIGNED_CAPTURE_SEMANTICS').join(C.upper));
Object.assign(renamed,{accepted_dependencies:C.accepted,required_dependencies:C.accepted,target_closure:C.closure,protected_paths:N.protectedPaths,prospective_compile_protection_entries:N.compileProtections,endpoint_count:C.endpoints.length,endpoints:C.endpoints,source_boundary_commit:C.source_commit,source_sha256:C.source.sha256,source_bytes:C.source.bytes,source_review_sha256:C.source_api.sha256,source_review_status:'PASS_'+C.upper+'_SOURCE_API',status:'FROZEN_REVIEWED_POOL_TRANSPORT_SOURCE_LOOKUP_FULL_GATE_REQUIRED'});
for(const [key,path]of Object.entries({accepted_import_receipt_sha256:'accepted_imports.json',endpoint_plan_sha256:'compile_source/harness/endpoint_plan.json',execution_inputs_sha256:'compile_source/harness/execution_inputs.json',harness_sha256:'compile_source/harness/compile_new_module.py',inventory_sha256:'compile_source/harness/import_inventory.json',lookup_full_gate_sha256:'lookup_full_gate.json',requirements_sha256:'requirements.json'}))renamed[key]=pin(path).sha256;
put('compile_source/first_compile_contract.json',renamed);
e=editor('install_new_source.py');e.names();
e.replace(H.identity(donor['compile_source/first_compile_contract.json']).sha256,pin('compile_source/first_compile_contract.json').sha256,1);
e.replace('FROZEN_REVIEWED_SIGNED_CAPTURE_SOURCE_LOOKUP_FULL_GATE_REQUIRED','FROZEN_REVIEWED_POOL_TRANSPORT_SOURCE_LOOKUP_FULL_GATE_REQUIRED',1);
e.replace('ee270bd6beb72b5d0f2fea0bba8085a7bb723b9f',C.source_commit,1);
e.replace('a8ef2b36534cb3f9dcccf454d4a49dc51536fd586d26ef116c3ba4a11b3855f4',C.source.sha256,1);
e.replace('==201','=='+N.protectedPaths,1);e.finish();
e=editor('restore_inputs.py');e.names();
for(const[p,count]of [['requirements.json',2],['checkout_payload_index.json',1]])e.replace(H.identity(donor[p]).sha256,pin(p).sha256,count);
const oldIndex=JSON.parse(donor['checkout_payload_index.json']),newIndex=JSON.parse(F['checkout_payload_index.json']);
e.replace('CHECKOUT_INDEX_BYTES = '+H.identity(donor['checkout_payload_index.json']).bytes,'CHECKOUT_INDEX_BYTES = '+pin('checkout_payload_index.json').bytes,1);
e.replace(oldIndex.git_tree,newIndex.git_tree,1);
e.replace(' == '+oldIndex.entry_count,' == '+newIndex.entry_count,2);
e.replace(' == '+oldIndex.total_payload_bytes,' == '+newIndex.total_payload_bytes,1);
e.replace("int('201')","int('"+N.protectedPaths+"')");
e.replace("int('200')","int('"+N.distinctPayloads+"')",1);
e.replace("'source_object_import_pairs': 90","'source_object_import_pairs': 32",1);
for(const line of [...new Set(e.get().split('\n').filter(x=>x.includes(' == 90')||x.includes(' == 91')))])e.replace(line,line.replaceAll(' == 90',' == 32').replaceAll(' == 91',' == 33'));
e.replace('THREE_DECLARED_ARTIFACTS_MATCH','TWO_DECLARED_ARTIFACTS_MATCH',1);e.finish();
for(const p of ['print_retained_diagnostics.py','workflow.yml.draft']){e=editor(p);e.names();e.finish();}
e=editor('owned_decoder/decode_owned_original.js',I.decoder,C.decoder_parent_commit,C.decoder_parent_prefix+'/decode_owned_original.js');e.names();e.finish();
return {F:t.F,D:t.D};
}
return deriveCore;
