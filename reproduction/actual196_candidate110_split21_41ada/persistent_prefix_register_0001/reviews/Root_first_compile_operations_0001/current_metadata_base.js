const rows=load("rootPersistentMetadataRows")||[];
const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
const eq=(name,got,want)=>rows.push({name,got,want,pass:JSON.stringify(sort(got))===JSON.stringify(sort(want))});
const g=p=>load("rootPersistentFile:"+p), plan=g("plan.json"), req=g("requirements.json"),inv=g("compile_source/harness/import_inventory.json"),inputs=g("compile_source/harness/execution_inputs.json"),ep=g("compile_source/harness/endpoint_plan.json"),idx=g("checkout_payload_index.json"),shape=g("expected_official_protection_shape.json"),contract=g("acceptance_contracts.json"),api=g("reference/current_Root_source_API_review.json"),peer=g("compile_source/independent_source_API_review.json"),manifest=load("rootPersistentOpsManifest"),request=load("rootPersistentOpsRequest"),decoderRequest=load("rootPersistentDecoderRequest");
const H=eval(load("rootHashModuleCode")+";({describe})");
const pin=p=>{const r=manifest.files.find(x=>x.path===p);return r?{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}:null;};
const typed=(name,record,required)=>{for(const[k,v]of Object.entries(required)){eq(name+"/"+k+"/present",Object.hasOwn(record,k),true);eq(name+"/"+k,record[k],v);}};
