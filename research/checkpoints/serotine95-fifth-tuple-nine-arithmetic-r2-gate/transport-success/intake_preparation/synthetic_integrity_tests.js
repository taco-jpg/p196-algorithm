function runSyntheticIntegrityChecks(U,git,D,A,c){
 const checks=[],clone=x=>JSON.parse(JSON.stringify(x));
 const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
 const reject=(name,f)=>{let e;try{f();}catch(x){e=String(x.message);}check(name,!!e);checks[checks.length-1].diagnostic=e;};
 for(const n of [0,1,55,56,63,64,65,127,128,129,4097,2097169]){
  const a=Uint8Array.from({length:n},(_,i)=>(i*73+(i>>>7)*19+11)&255);
  for(const steps of [[1,7,64,257,1024],[2097152]]){
   let s=D.create("sha256"),g=D.gitCreate(n),crc=0xffffffff,p=0,j=0;
   while(p<n){const end=Math.min(n,p+steps[j++%steps.length]),part=a.subarray(p,end);D.update(s,part);D.update(g,part);crc=D.crcUpdate(crc,part);s=clone(s);g=clone(g);p=end;}
   const label=n+"/"+steps.join("-");
   check("sha256:"+label,D.finish(s)===U.sha256(a));check("git_sha1:"+label,D.finish(g)===git(a));check("crc32:"+label,D.crcFinish(crc)===U.crc32(a));
  }
 }
 for(const [msg,sha256,sha1]of [
 ["","e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","da39a3ee5e6b4b0d3255bfef95601890afd80709"],
 ["abc","ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad","a9993e364706816aba3e25717850c26c9cd0d89d"]]){
  let a=U.utf8encode(msg),s=D.create("sha256"),g=D.create("sha1");D.update(s,a);D.update(g,a);check("known_sha256:"+msg,D.finish(s)===sha256);check("known_sha1:"+msg,D.finish(g)===sha1);
 }
 const chunk=2097152;
 function map(kind){
  const size=kind==="object"?c.selected_object.bytes:c.original.artifact_bytes;
  const chunks=Array.from({length:Math.ceil(size/chunk)},(_,i)=>({index:i,offset:i*chunk,path:(kind==="object"?"selected_object_parts/":"archive_parts/")+"part-"+String(i).padStart(4,"0")+".bin",bytes:Math.min(chunk,size-i*chunk),sha256:"0".repeat(64),git_blob:"1".repeat(40),...(kind==="object"?{crc32:"2".repeat(8)}:{})}));
  return kind==="object"?{schema:"p196-exact-consecutive-selected-object-chunks-v1",original:c.original,selected_object:c.selected_object,original_member:{bytes:size,sha256:c.selected_object.sha256,git_blob:"3".repeat(40),crc32:"4".repeat(8),carrier_path:"members/"+c.selected_object.member},chunk_bytes:chunk,chunk_count:12,chunks,original_member_crc32:"4".repeat(8),mathematical_acceptance:null}:{schema:"p196-exact-consecutive-zip-chunks-v1",original:c.original,original_zip_git_blob:"3".repeat(40),bytes:size,sha256:c.original.artifact_sha256,chunks};
 }
 for(const kind of ["object","zip"]){
  const m=map(kind),expected=A.validateMap(kind,m);
  check(kind+":valid_metadata",expected.size===(kind==="object"?24831688:15856036));
  const bads=[["changed_run",x=>x.original.run_id++],["missing_part",x=>x.chunks.pop()],["offset",x=>x.chunks[1].offset++],["path_escape",x=>x.chunks[1].path="../part-0001.bin"],["index",x=>x.chunks[1].index=0],["oversized_part",x=>x.chunks[0].bytes=chunk+1],["extra_part",x=>x.chunks.push(x.chunks[0])],["bad_sha",x=>x.chunks[0].sha256="x".repeat(64)]];
  if(kind==="object")bads.push(["changed_object",x=>x.selected_object.bytes++],["acceptance_claim",x=>x.mathematical_acceptance="PASS"],["crc_mismatch",x=>x.original_member_crc32="f".repeat(8)]);
  for(const[n,f]of bads){let b=clone(m);f(b);reject(kind+":"+n,()=>A.validateMap(kind,b));}
  const bytes=Uint8Array.from({length:chunk},(_,i)=>(i*31+17)&255);
  m.chunks[0].sha256=U.sha256(bytes);m.chunks[0].git_blob=git(bytes);
  if(kind==="object")m.chunks[0].crc32=U.crc32(bytes).toString(16).padStart(8,"0");
  let state=A.begin(kind,m),receipt=A.append(state,bytes);
  check(kind+":one_synthetic_part",receipt.passed&&state.bytes===chunk&&state.next_index===1);
  state=clone(state);check(kind+":serializable_bounded_state",JSON.stringify(state).length<10000);
  reject(kind+":premature_finish",()=>A.finish(clone(state)));
  reject(kind+":repeated_part",()=>A.append(clone(state),bytes));
  reject(kind+":oversized_input",()=>A.append(clone(state),new Uint8Array(chunk+1)));
  reject(kind+":nonbyte_input",()=>A.append(clone(state),[]));
 }
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,
 maximum_synthetic_buffer_bytes:2097169,real_payload_reads:0,old_evidence_validator_invocations:0,native_execution:0};
}
