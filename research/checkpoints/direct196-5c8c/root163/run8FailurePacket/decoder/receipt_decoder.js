function decodeOriginalBlobLog(log, expected, H, B) {
 const require=(x,s)=>{if(!x)throw Error(s);};
 const allowed=["BOOTSTRAP.json","ACTIVATION.detached.json","ACTIVATION_BINDING.json","ROOT_SELECTED_AUTHORIZATION.json","ENTRY_RESULT.json","HELPER_RECEIPT.json","COLLECTION.json","TRANSPORT_TESTS.json"];
 function decode64(s){
   require(s.length%4===0&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s),"base64 syntax");
   const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let p=0;
   for(let i=0;i<s.length;i+=4){const a=tab.indexOf(s[i]),b=tab.indexOf(s[i+1]),c=s[i+2]==="="?0:tab.indexOf(s[i+2]),d=s[i+3]==="="?0:tab.indexOf(s[i+3]),n=(a<<18)|(b<<12)|(c<<6)|d;if(p<out.length)out[p++]=(n>>>16)&255;if(p<out.length)out[p++]=(n>>>8)&255;if(p<out.length)out[p++]=n&255;}
   require(B.base64(out)===s,"base64 canonical");return out;
 }
 require(H.utf8(log).length<=4*1024*1024,"whole log cap");let current=null,summary=null,total=0;const files={},rows=[];
 for(let line of log.split(/\r?\n/)){
   const stamp=/^(?:\uFEFF)?\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.[0-9]{1,9})?Z /.exec(line);if(stamp)line=line.slice(stamp[0].length);
   const m=/^P196_EXACT_BLOB_RECEIPT_(BEGIN|CHUNK|END|SET) (.*)$/.exec(line);if(!m)continue;const v=JSON.parse(m[2]);
   if(m[1]==="BEGIN"){
     require(!current&&allowed.includes(v.name)&&!files[v.name],"unique allowed begin");
     require(String(v.run_id)===String(expected.run_id)&&v.head===expected.head,"actual context");
     require(Number.isSafeInteger(v.bytes)&&v.bytes>=0&&v.bytes<=256*1024,"member bound");
     require(v.base64_characters===4*Math.ceil(v.bytes/3)&&v.chunks===Math.ceil(v.base64_characters/3072),"geometry");
     current={meta:v,parts:[]};continue;
   }
   if(m[1]==="CHUNK"){
     require(current&&v.name===current.meta.name&&v.index===current.parts.length&&v.index<current.meta.chunks,"chunk order");
     require(typeof v.data==="string"&&v.data.length===Math.min(3072,current.meta.base64_characters-v.index*3072),"chunk width");current.parts.push(v.data);continue;
   }
   if(m[1]==="END"){
     require(current&&v.name===current.meta.name&&current.parts.length===current.meta.chunks,"matching complete end");
     const wire=current.parts.join("");require(wire.length===current.meta.base64_characters,"wire length");
     const bytes=decode64(wire),text=B.utf8Text(bytes),pin=H.pin(text);
     for(const k of ["bytes","sha256","git_blob"])require(pin[k]===v[k]&&pin[k]===current.meta[k],"complete receipt pin "+k);
     total+=bytes.length;require(total<=512*1024,"receipt set bound");files[v.name]={content:text,pin,value:JSON.parse(text)};rows.push({name:v.name,...pin});current=null;continue;
   }
   require(!current&&!summary,"one terminal summary");summary=v;
 }
 require(!current&&summary&&summary.files===rows.length&&summary.raw_bytes===total&&summary.frame_bytes<=1024*1024,"complete exact summary");
 require(files["ACTIVATION.detached.json"].content===expected.activation_raw,"exact original activation");
 const binding=files["ACTIVATION_BINDING.json"].value;require(binding.status==="PASS"&&binding.commit===expected.head&&binding.manifest.git_blob===expected.activation_git,"actual exact guard");
 return {report:{schema:"p196.single-large-blob.actual-original-receipt-decoding.v1",status:"EXACT_ORIGINAL_RECEIPTS_RECOVERED",run_id:expected.run_id,job_id:expected.job_id,head:expected.head,log:H.pin(log),records:rows,total_bytes:total,frame_bytes:summary.frame_bytes,no_artifact_reacquisition:true,no_post_or_native_or_ref_actions:true},files};
}
return decodeOriginalBlobLog;