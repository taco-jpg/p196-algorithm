function runProfileBootstrapFixtures(U,D,bootstrap,reader){
 const bytes=s=>U.utf8encode(s),tests=[],expect=(name,f,ok)=>{let result,error;try{result=f();}catch(e){error=String(e);}const pass=ok?error===undefined:error!==undefined;tests.push({name,expected:ok?"ACCEPT":"REJECT",status:pass?"PASS":"FAIL",...(error?{observed_error:error}:{})});if(!pass)throw Error(name);return result;};
 function make(names=["artifact-bindings.json","sample.txt"]){
  const body=bytes("ok"),mp={bytes:2,sha256:U.sha256(body)},manifest={files:{}},parts=[];let local=0;
  for(const name of names){
   if(name!=="artifact-bindings.json")manifest.files[name]=mp;
   const n=bytes(name),x=new Uint8Array(46+n.length),v=new DataView(x.buffer);
   v.setUint32(0,0x02014b50,true);v.setUint16(10,0,true);v.setUint32(16,0x12345678,true);v.setUint32(20,2,true);v.setUint32(24,2,true);v.setUint16(28,n.length,true);v.setUint32(42,local,true);x.set(n,46);parts.push(x);local+=30+n.length+2;
  }
  const central=parts.reduce((n,p)=>n+p.length,0),all=new Uint8Array(local+central+22);let at=local;for(const p of parts){all.set(p,at);at+=p.length;}
  const v=new DataView(all.buffer);v.setUint32(at,0x06054b50,true);v.setUint16(at+8,names.length,true);v.setUint16(at+10,names.length,true);v.setUint32(at+12,central,true);v.setUint32(at+16,local,true);
  return{all,at,local,mp,manifest,expected:{bytes:all.length},recovered:{}};
 }
 function run(x){return bootstrap(x.expected,x.all,0,x.mp,x.manifest,x.recovered,U);}
 expect("valid complete original manifest directory",()=>run(make()),true);
 expect("unsafe traversal rejected",()=>run(make(["artifact-bindings.json","../escape"])),false);
 expect("duplicate central member rejected",()=>run(make(["artifact-bindings.json","artifact-bindings.json"])),false);
 expect("fixed member count cap rejected",()=>{const x=make();new DataView(x.all.buffer).setUint16(x.at+8,241,true);new DataView(x.all.buffer).setUint16(x.at+10,241,true);return run(x);},false);
 expect("central offset outside final extent rejected",()=>{const x=make();new DataView(x.all.buffer).setUint32(x.at+16,x.all.length+1,true);return run(x);},false);
 expect("manifest size mismatch rejected",()=>{const x=make();x.manifest.files["sample.txt"]={bytes:3,sha256:x.mp.sha256};return run(x);},false);
 expect("recovered original pin mismatch rejected",()=>{const x=make();x.recovered["members/sample.txt"]={bytes:2,sha256:"0".repeat(64),git_blob:"0".repeat(40)};return run(x);},false);
 expect("fixed per-member expansion cap rejected",()=>{const x=make();new DataView(x.all.buffer).setUint32(x.local+24,67108865,true);return run(x);},false);
 const b=bytes("ok"),sha=D.create("sha256");D.update(sha,b);const hash=D.finish(sha),crc=D.crcFinish(D.crcUpdate(0xffffffff,b)).toString(16).padStart(8,"0");
 function state(patch={}){return{finished:true,selected:{"sample.txt":{received:2,parts:[Array.from(b)],expected:{bytes:2,compressed_bytes:2,compression:0,sha256:hash,crc32:crc,git_blob:null,git_binding:"COMPUTE_FROM_AUTHENTICATED_ORIGINAL_MEMBER",...patch}}}};}
 const good=expect("computed Git allowed only for exact original SHA and CRC",()=>reader.inflateSelected(state(),"sample.txt",null),true);
 expect("unlabelled missing Git binding rejected",()=>reader.inflateSelected(state({git_binding:null}),"sample.txt",null),false);
 expect("wrong original SHA rejected despite derived Git mode",()=>reader.inflateSelected(state({sha256:"0".repeat(64)}),"sample.txt",null),false);
 return{schema:"p196-profile16-central-bootstrap-synthetic-fixtures-v1",status:"PASS",checks_passed:tests.length,checks_failed:0,tests,actual_artifact_bytes_used:0,native_calls:0,derived_git_fixture_result:{bytes:good.bytes,sha256:good.sha256,git_blob:good.git_blob,crc32:good.crc32}};
}