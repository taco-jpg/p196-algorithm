function checkSelectedDecoder(selectedBody, integrityBody) {
 const H=new Function(integrityBody+"\nreturn {pin,utf8};")();
 const pin=v=>{const q=H.pin(v);return {bytes:q.bytes,sha256:q.sha256,git_blob:q.blob};};
 const decode=new Function(selectedBody+"\nreturn decodeExactJobLog;")();
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function enc(bytes){let out="";for(let i=0;i<bytes.length;i+=3){const a=bytes[i],b=bytes[i+1],c=bytes[i+2];out+=alphabet[a>>2]+alphabet[((a&3)<<4)|((b||0)>>4)]+(b===undefined?"=":alphabet[((b&15)<<2)|((c||0)>>6)])+(c===undefined?"=":alphabet[c&63]);}return out;}
 const run={run_id:"SYNTHETIC_ONLY",run_attempt:"1",commit:"f".repeat(40)};
 function frames(files){
  const entries=files.map(([path,bytes],id)=>{const data=enc(bytes);return {id,path,raw:pin(bytes),encoded_bytes:data.length,chunks:Math.ceil(data.length/12000),data};});
  const index={schema:"p196.exact-job-log-transport.v2",scope:"native-new-targets",encoding:"RAW_BYTES_BASE64_CONCATENATE_IN_NUMBERED_ORDER",qualification:run,chunk_characters:12000,max_raw_bytes:18*1024*1024,max_encoded_bytes:24*1024*1024,raw_bytes:entries.reduce((a,e)=>a+e.raw.bytes,0),encoded_bytes:entries.reduce((a,e)=>a+e.encoded_bytes,0),entries:entries.map(({data,...e})=>e)};
  const ib=H.utf8(JSON.stringify(index)+"\n"),ip=pin(ib),out=[{tag:"BEGIN",index:ip,index_base64:enc(ib)}];
  for(const e of entries)for(let part=0;part<e.chunks;part++){const data=e.data.slice(part*12000,(part+1)*12000);out.push({tag:"CHUNK",index_git:ip.git_blob,file:e.id,part,parts:e.chunks,ascii_sha256:pin(data).sha256,data});}
  out.push({tag:"END",index:ip,chunk_frames:out.length-1,raw_bytes:index.raw_bytes,encoded_bytes:index.encoded_bytes,files:files.length});return out;
 }
 const log=f=>f.map(x=>"P196_EXACT_V2 "+JSON.stringify(x)).join("\n");
 const rows=[],check=(name,f)=>{try{if(!f())throw Error("false");rows.push({check:name,passed:true});}catch(e){rows.push({check:name,passed:false,error:String(e)});}};
 const fails=f=>{try{f();return false;}catch{return true;}};
 const modules=["BTwoEightNineFourthBound","BOneFiveTenFourthLowerBound"];
 for(const m of modules){
  const files=[["new_raw_objects/P196/Direct196Overflow/"+m+".olean",[0,255,3,128,9]],["new_gate_evidence/"+m+"/strict-build.log",H.utf8("synthetic exact log\n")]];
  check("new raw object and action paths "+m,()=>{const r=decode(log(frames(files)),"native-new-targets",pin,run);return JSON.stringify(r.files.map(x=>[x.path,x.bytes]))===JSON.stringify(files);});
 }
 for(const m of ["BTwoFourteenTwelveSixReturn","BTenFifteenZeroFourth"])check("reject already accepted old object "+m,()=>fails(()=>decode(log(frames([["new_raw_objects/P196/Direct196Overflow/"+m+".olean",[1]]])),"native-new-targets",pin,run)));
 const good=frames([["new_gate_evidence/accepted.json",H.utf8("{}\n")],["new_gate_evidence/completion.json",H.utf8("{}\n")]]);
 check("actual registry and completion allowlist",()=>decode(log(good),"native-new-targets",pin,run).files.length===2);
 check("truncated terminal rejected",()=>fails(()=>decode(log(good.slice(0,-1)),"native-new-targets",pin,run)));
 const altered=JSON.parse(JSON.stringify(good));altered[1].ascii_sha256="0".repeat(64);
 check("altered chunk SHA rejected",()=>fails(()=>decode(log(altered),"native-new-targets",pin,run)));
 const reordered=JSON.parse(JSON.stringify(good));[reordered[1],reordered[2]]=[reordered[2],reordered[1]];
 check("reordered chunks rejected",()=>fails(()=>decode(log(reordered),"native-new-targets",pin,run)));
 check("wrong actual run identity rejected",()=>fails(()=>decode(log(good),"native-new-targets",pin,{...run,run_id:"OTHER"})));
 check("supplier object rejected",()=>fails(()=>decode(log(frames([["new_raw_objects/P196/Direct196Overflow/BTenEighteenZeroNineReturn.olean",[1]]])),"native-new-targets",pin,run)));
 return {schema:"p196.hosted-normalization.decoder-delta-tests.v1",status:rows.every(x=>x.passed)?"PASS_SYNTHETIC_ONLY":"FAILED",passed:rows.filter(x=>x.passed).length,failed:rows.filter(x=>!x.passed).length,checks:rows,synthetic_fixtures_only:true,native_actions:0};
}
