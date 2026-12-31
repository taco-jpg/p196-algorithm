function fixtureLog(path,payload,pin,run={run_id:"SYNTHETIC_REVIEW_ONLY",run_attempt:"1",commit:"0123456789012345678901234567890123456789"}) {
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const enc=b=>{let s="";for(let i=0;i<b.length;i+=3){const a=b[i],c=b[i+1],d=b[i+2];s+=abc[a>>2]+abc[((a&3)<<4)|((c||0)>>4)]+(i+1<b.length?abc[((c&15)<<2)|((d||0)>>6)]:"=")+(i+2<b.length?abc[d&63]:"=");}return s;};
 const bytes=s=>Array.from(s,c=>c.charCodeAt(0)),n=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.blob||p.git_blob});
 const data=enc(payload),chunks=data?Array.from({length:Math.ceil(data.length/12000)},(_,i)=>data.slice(i*12000,(i+1)*12000)):[];
 const index={schema:"p196.exact-job-log-transport.v2",scope:"native-new-targets",encoding:"RAW_BYTES_BASE64_CONCATENATE_IN_NUMBERED_ORDER",entries:[{id:0,path,raw:n(pin(payload)),encoded_bytes:data.length,chunks:chunks.length}],raw_bytes:payload.length,encoded_bytes:data.length,chunk_characters:12000,max_raw_bytes:18*1024*1024,max_encoded_bytes:24*1024*1024,qualification:run};
 const ib=JSON.stringify(index),ip=n(pin(ib));
 const frames=[{tag:"BEGIN",index:ip,index_base64:enc(bytes(ib))},...chunks.map((data,part)=>({tag:"CHUNK",index_git:ip.git_blob,file:0,part,parts:chunks.length,ascii_sha256:pin(data).sha256,data})),{tag:"END",index:ip,chunk_frames:chunks.length,files:1,raw_bytes:payload.length,encoded_bytes:data.length}];
 return {text:frames.map(f=>"2026-12-29T22:01:00.000Z P196_EXACT_V2 "+JSON.stringify(f)).join("\n"),run,payload,path};
}
function decoderFixtures(oldText,newText,pin) {
 const old=new Function(oldText+";return decodeExactJobLog;")(),selected=new Function(newText+";return decodeExactJobLog;")(),rows=[];
 const test=(name,run,wanted)=>{try{const value=run();rows.push({name,passed:wanted==="accept",actual:"accepted",detail:value.status});}catch(e){rows.push({name,passed:wanted==="reject",actual:"rejected",detail:String(e)});}};
 const payload=[0,1,17,128,255,42];
 for(const name of ["BTwoEightNineFourthBound","BOneFiveTenFourthLowerBound"]){
  for(const path of ["new_raw_objects/P196/Direct196Overflow/"+name+".olean","new_gate_evidence/"+name+"/strict-build.log"]){
   const f=fixtureLog(path,payload,pin);
   test("old decoder rejects new path: "+path,()=>old(f.text,"native-new-targets",pin,f.run),"reject");
   test("selected decoder restores new path: "+path,()=>{const r=selected(f.text,"native-new-targets",pin,f.run);if(JSON.stringify(r.files[0].bytes)!==JSON.stringify(payload))throw Error("payload differs");return r;},"accept");
  }
 }
 for(const name of ["BTwoFourteenTwelveSixReturn","BTenFifteenZeroFourth","AcceptedProvider"]){const f=fixtureLog("new_raw_objects/P196/Direct196Overflow/"+name+".olean",payload,pin);test("selected rejects old/supplier "+name,()=>selected(f.text,"native-new-targets",pin,f.run),"reject");}
 for(const name of ["accepted.json","completion.json"]){const f=fixtureLog("new_gate_evidence/"+name,[],pin);test("empty synthetic zero-chunk "+name,()=>selected(f.text,"native-new-targets",pin,f.run),"accept");}
 const f=fixtureLog("new_gate_evidence/BTwoEightNineFourthBound/strict-build.log",Array.from({length:19000},(_,i)=>i%256),pin);
 test("multi-chunk timestamp transport",()=>selected(f.text,"native-new-targets",pin,f.run),"accept");
 test("reject omitted terminal",()=>selected(f.text.split("\n").slice(0,-1).join("\n"),"native-new-targets",pin,f.run),"reject");
 test("reject reordered chunks",()=>{const a=f.text.split("\n");[a[1],a[2]]=[a[2],a[1]];return selected(a.join("\n"),"native-new-targets",pin,f.run);},"reject");
 test("reject altered chunk digest",()=>selected(f.text.replace('"ascii_sha256":"','"ascii_sha256":"0'),"native-new-targets",pin,f.run),"reject");
 test("reject wrong run identity",()=>selected(f.text,"native-new-targets",pin,{...f.run,run_id:"DIFFERENT_SYNTHETIC_RUN"}),"reject");
 test("reject duplicated complete transport",()=>selected(f.text+"\n"+f.text,"native-new-targets",pin,f.run),"reject");
 return {schema:"p196.distinct-hosted-decoder-fixtures.v1",status:rows.every(r=>r.passed)?"PASS_SYNTHETIC_ONLY":"FIXTURE_FINDING",passed:rows.filter(r=>r.passed).length,failed:rows.filter(r=>!r.passed).length,checks:rows,synthetic_only:true,actual_evidence_decoded:0,provider_bytes_used:0,native_actions:0};
}