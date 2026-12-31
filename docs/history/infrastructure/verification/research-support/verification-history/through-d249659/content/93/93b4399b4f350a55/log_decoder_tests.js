function runDecoderTests(source, h) {
 const decode=new Function(source+"\nreturn decodeExactJobLog;")();
 const p=b=>{const x=h.pin(b);return {bytes:x.bytes,sha256:x.sha256,git_blob:x.blob};};
 function enc(bytes){const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<bytes.length;i+=3){const x=bytes[i],y=bytes[i+1],z=bytes[i+2];s+=a[x>>2]+a[((x&3)<<4)|((y??0)>>4)]+(i+1<bytes.length?a[((y&15)<<2)|((z??0)>>6)]:"=")+(i+2<bytes.length?a[z&63]:"=");}return s;}
 const ascii=s=>Array.from(s,x=>x.charCodeAt(0));
 const run={run_id:123456789,run_attempt:1,commit:"0123456789abcdef0123456789abcdef01234567"};
 function frames(scope,files){let raws=0,encoded=0;const entries=[],prepared=[];for(let i=0;i<files.length;i++){const [path,b]=files[i],s=enc(b),chunks=[];for(let j=0;j<s.length;j+=12000)chunks.push(s.slice(j,j+12000));entries.push({id:i,path,raw:p(b),encoded_bytes:s.length,chunks:chunks.length});prepared.push(chunks);raws+=b.length;encoded+=s.length;}
 const index={schema:"p196.exact-job-log-transport.v2",scope,encoding:"RAW_BYTES_BASE64_CONCATENATE_IN_NUMBERED_ORDER",entries,raw_bytes:raws,encoded_bytes:encoded,chunk_characters:12000,max_raw_bytes:18*1024*1024,max_encoded_bytes:24*1024*1024,qualification:{...run,fixture_only:true}};
 const ib=ascii(JSON.stringify(index,null,2)+"\n"),ip=p(ib),rows=[{tag:"BEGIN",index:ip,index_base64:enc(ib)}];let count=0;
 for(const e of entries)for(let j=0;j<e.chunks;j++){const s=prepared[e.id][j];rows.push({tag:"CHUNK",index_git:ip.git_blob,file:e.id,part:j,parts:e.chunks,ascii_sha256:p(s).sha256,data:s});count++;}
 rows.push({tag:"END",index:ip,chunk_frames:count,files:entries.length,raw_bytes:raws,encoded_bytes:encoded});return rows;}
 const wire=rows=>"\uFEFF2026-12-24T17:22:25.6767963Z fixture only\n"+rows.map(x=>"2026-12-24T17:22:25.6767963Z P196_EXACT_V2 "+JSON.stringify(x)+"\r").join("\n")+"\n";
 const binary=Array.from({length:20003},(_,i)=>(i*73+19)%256),input=[["new_raw_objects/P196/Direct196Overflow/BTwoFourteenTwelveSixReturn.olean",binary],["new_gate_evidence/BTwoFourteenTwelveSixReturn/strict-build.log",[]]],rows=frames("native-new-targets",input),checks=[];
 function check(id,f){try{if(!f())throw Error("assertion false");checks.push({id,pass:true});}catch(e){checks.push({id,pass:false,error:String(e)});}}
 function reject(id,rs,r=run,scope="native-new-targets"){check(id,()=>{try{decode(wire(rs),scope,h.pin,r);return false;}catch(_){return true;}});}
 const out=decode(wire(rows),"native-new-targets",h.pin,run);
 check("binary_multichunk_and_empty_log",()=>out.files.length===2&&out.files[0].bytes.length===binary.length&&out.files[0].bytes.every((x,i)=>x===binary[i])&&out.files[1].bytes.length===0);
 const m=frames("maintenance",[["maintenance/generated.diff",ascii("fixture-only generated diff\n")]]);check("maintenance_exact_fixture",()=>decode(wire(m),"maintenance",h.pin,run).files.length===1);
 reject("missing_terminal",rows.slice(0,-1));reject("missing_chunk",[rows[0],...rows.slice(2)]);
 reject("reordered_chunks",[rows[0],rows[2],rows[1],...rows.slice(3)]);
 reject("duplicate_chunk",[rows[0],rows[1],...rows.slice(1)]);
 const tamper=JSON.parse(JSON.stringify(rows));tamper[1].data="A"+tamper[1].data.slice(1);reject("tampered_chunk",tamper);
 reject("wrong_run",rows,{...run,run_id:run.run_id+1});reject("wrong_scope",rows,run,"maintenance");
 const extra=JSON.parse(JSON.stringify(rows));extra.push(rows.at(-1));reject("duplicate_terminal",extra);
 const result={schema:"p196.v2.log-decoder.executed-fixture-checks",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks:checks.length,failures:checks.filter(x=>!x.pass).length,rows:checks,fixture_qualification:"Synthetic codec inputs only; no workflow, Python, native action, object acceptance, or real evidence inferred.",decoder:p(source),native_actions:0,ref_mutations:0};
 return result;
}
