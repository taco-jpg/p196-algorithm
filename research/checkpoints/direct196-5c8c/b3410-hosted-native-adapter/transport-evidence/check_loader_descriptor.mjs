export function checkLoader(I, pin) {
 const D=JSON.parse(I["NORMALIZED_DESCRIPTOR.json"]),T=JSON.parse(I["transport129.corrected.json"]);
 const A=JSON.parse(I["carrier_aliases.proposed.json"]),C=JSON.parse(I["decoder_contracts.json"]),M=JSON.parse(I["MANIFEST.json"]);
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),add=(id,pass)=>checks.push({id,pass:Boolean(pass)});
 add("table-pin",eq(D.complete_provider_table,pin(I["transport129.corrected.json"])));
 add("manifest-pin",eq(D.manifest,pin(I["MANIFEST.json"])));
 add("codec-pin",eq(D.decoder_contracts,pin(I["decoder_contracts.json"])));
 add("alias-pin",eq(D.fetch_map.proposed_raw_aliases,pin(I["carrier_aliases.proposed.json"])));
 add("complete129",D.modules.length===129&&T.rows.length===129&&new Set(D.modules.map(x=>x.module)).size===129);
 add("standard-roots",eq(D.standard_runtime_roots,["Lean","Std"]));
 const kinds={actions_artifact_member:"actions-artifact-member",accepted_zip_member:"complete-accepted-zip",ordinary_git_file:"raw"};
 for(let i=0;i<T.rows.length;i++){
  const r=T.rows[i],d=D.modules[i],path=r.module.replaceAll(".","/");
  add("normalized:"+r.module,d.module===r.module&&d.row_pointer==="/rows/"+i&&
   d.source_relative_path==="sources/"+path+".lean"&&d.object_relative_path==="lib/"+path+".olean"&&
   r.destination.source==="stage/"+d.source_relative_path&&r.destination.object==="stage/"+d.object_relative_path&&
   d.source_decoder===(r.source_transport.kind==="actions_artifact_member"?"actions-artifact-member":"raw")&&
   d.object_decoder===(r.object_transport.codec??kinds[r.object_transport.kind]));
 }
 const fp=new Map(T.physical_git_inputs.map(x=>[x.pin.git_blob,x]));
 add("exact90-aliases",A.entries.length===90&&new Set(A.entries.map(x=>x.sha)).size===90);
 for(const a of A.entries){
  const p=fp.get(a.sha);
  add("alias:"+a.sha,p&&a.path==="carriers/git/"+a.sha+".bin"&&a.mode==="100644"&&a.type==="blob"&&
   eq(a.expected_pin,p.pin)&&a.original_url===p.url&&eq(a.roles,p.roles));
 }
 add("aliases-not-committed",A.commit===null&&A.packet_repository_prefix===null&&D.fetch_map.new_commit===null&&D.fetch_map.new_packet_prefix===null);
 add("four-representatives",Object.keys(D.representatives).length===4);
 for(const [name,x]of Object.entries(D.representatives)){
  const r=T.rows.find(r=>r.module===name);
  add("representative:"+name,eq(x.source_pin,r.raw_source)&&eq(x.object_pin,r.raw_object)&&
   eq(x.imports,r.imports)&&eq(x.source_transport,r.source_transport)&&eq(x.object_transport,r.object_transport)&&eq(x.original_qualification,r.original_authority));
 }
 for(const codec of ["json-zlib-base64-file","base64-gzip","concat-base64-gzip","json-zlib-base64-payload"])
  add("codec-count:"+codec,C.profiles[codec].selected_objects===T.rows.filter(r=>r.object_transport.codec===codec).length);
 add("producer-identity",eq(C.references.json_file_producer,pin(I["reference/json_file_producer.py"])));
 add("decoder-identity",eq(C.references.existing_priority9_decoder,pin(I["reference/priority9_decoder.py"])));
 add("exact-files-producer",I["reference/json_file_producer.py"].includes('"files": {name: encoded(data) for name, data in sorted(files.items())}')&&
  I["reference/json_file_producer.py"].includes('"encoding": "zlib+base64", "data": base64.b64encode(packed).decode()'));
 add("exact-payload-decoder",I["reference/priority9_decoder.py"].includes('encoded = packet["payload"].encode("ascii")')&&
  I["reference/priority9_decoder.py"].includes('raw = inflate(compressed, 15, record["object"]["bytes"], module)'));
 add("runtime-remains-unknown",Object.values(D.receiver_observations).every(x=>x===null)&&eq(D.receiver_observations,M.receiver_observations));
 add("no-payload-operation",D.raw_object_reads===0&&D.encoded_carrier_reads===0&&D.native_actions===0&&A.new_carrier_bytes===0);
 const failed=checks.filter(c=>!c.pass).length;
 return {schema:"p196.b3410.loader-descriptor-checks.v1",status:failed?"FAILED":"PASS_METADATA_ONLY",passed:checks.length-failed,failed,checks,source_execution:0,raw_object_reads:0,carrier_reads:0,native_actions:0};
}
if(typeof process!=="undefined" && process.argv?.[1] && import.meta.url.endsWith(process.argv[1].replaceAll("\\","/"))){
 const fs=await import("node:fs"),path=await import("node:path"),crypto=await import("node:crypto");
 const root=process.argv[2]||".",spec=JSON.parse(fs.readFileSync(path.join(root,"LOADER_CHECK_INPUTS.json"),"utf8")),I={};
 const pin=s=>{const b=Buffer.from(s,"utf8");return{bytes:b.length,sha256:crypto.createHash("sha256").update(b).digest("hex"),git_blob:crypto.createHash("sha1").update(Buffer.from("blob "+b.length+"\0")).update(b).digest("hex")};};
 for(const [name,p]of Object.entries(spec.files)){
  I[name]=fs.readFileSync(path.join(root,name),"utf8");if(JSON.stringify(pin(I[name]))!==JSON.stringify(p))throw Error("Input identity "+name);
 }
 const result=checkLoader(I,pin);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
}
