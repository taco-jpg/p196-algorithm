
function b64decode(s) {
 const A="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(typeof s!=="string"||s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("base64");
 const out=[];for(let i=0;i<s.length;i+=4){const a=A.indexOf(s[i]),b=A.indexOf(s[i+1]),c=s[i+2]==="="?0:A.indexOf(s[i+2]),d=s[i+3]==="="?0:A.indexOf(s[i+3]);out.push((a<<2)|(b>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));else if(b&15)throw Error("padding");if(s[i+3]!=="=")out.push(((c&3)<<6)|d);else if(s[i+2]!=="="&&(c&3))throw Error("padding");}return out;
}
function utf8decode(a) {
 const out=[];for(let i=0;i<a.length;){const b=a[i++];let n,len,min;if(b<128){out.push(String.fromCodePoint(b));continue;}if(b>=194&&b<=223){n=b&31;len=1;min=128;}else if(b>=224&&b<=239){n=b&15;len=2;min=2048;}else if(b>=240&&b<=244){n=b&7;len=3;min=65536;}else throw Error("UTF8");
 for(let j=0;j<len;j++){if(i>=a.length||a[i]<128||a[i]>191)throw Error("UTF8 continuation");n=(n<<6)|(a[i++]&63);}if(n<min||n>1114111||(n>=55296&&n<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(n));}return out.join("");
}

function decodeOwned(log, hash, utf8) {
 const frames=[];for(const line of log.split("\n")){const body=line.replace(/^\d{4}-\d\d-\d\dT[0-9:.]+Z /,"");if(!body.startsWith("{"))continue;let j;try{j=JSON.parse(body);}catch{continue;}if(typeof j.kind==="string"&&j.kind.startsWith("OWNED_"))frames.push(j);}
 const beginnings=frames.filter(x=>x.kind==="OWNED_DIAGNOSTIC_BEGIN"),ends=frames.filter(x=>x.kind==="OWNED_DIAGNOSTIC_END");if(beginnings.length!==1||ends.length!==1||beginnings[0].files_planned!==20)throw Error("boundaries");
 const roles=["coordinator_failure","restoration_driver_log","restoration_failure","restoration_started","runtime_restoration_log","runtime_layout_receipt","download_receipt","restored_inputs","native_runtime_failed","native_runtime_ready","new_source_installation_log","compile_helper_log","compiler_stage_log","compiler_workspace_log","compiler_stage_started","compiler_stage_receipt","compiler_stage_mirrors","compiler_workspace_receipt","compile_invocation","installation_receipt"];
 const records=[],files=[];let active=null,total=0;
 for(const x of frames){
  if(x.kind==="OWNED_DIAGNOSTIC_BEGIN"||x.kind==="OWNED_DIAGNOSTIC_END")continue;
  if(x.kind==="OWNED_FILE_NOT_EXPORTED"){if(active||x.role!==roles[records.length])throw Error("order");records.push(x);continue;}
  if(x.kind==="OWNED_FILE_BEGIN"){if(active||x.role!==roles[records.length]||x.status!=="EXACT_RAW_BYTES"||!Number.isInteger(x.bytes)||x.bytes<0||x.bytes>2097152||x.chunks!==Math.ceil(x.bytes/3072))throw Error("begin");active={header:x,count:0,bytes:[]};continue;}
  if(x.kind==="OWNED_FILE_CHUNK"){if(!active||x.role!==active.header.role||x.index!==active.count)throw Error("chunk");const b=b64decode(x.data_base64);if(b.length>3072)throw Error("chunk bound");active.count++;active.bytes.push(...b);continue;}
  if(x.kind==="OWNED_FILE_END"){if(!active||x.role!==active.header.role||active.count!==active.header.chunks)throw Error("end");const a={...active.header},b={...x};delete a.kind;delete b.kind;if(JSON.stringify(a)!==JSON.stringify(b))throw Error("header");const text=utf8decode(active.bytes);if(active.bytes.length!==x.bytes||utf8(text).length!==x.bytes||hash(text)!==x.sha256)throw Error("bytes");total+=x.bytes;if(total>8388608)throw Error("total");records.push(x);files.push({role:x.role,path:x.path,bytes:x.bytes,sha256:x.sha256,text});active=null;continue;}
  throw Error("unknown");
 }
 if(active||records.length!==20||total!==ends[0].raw_bytes_exported||files.length!==ends[0].files_exported)throw Error("incomplete");
 for(let i=0;i<20;i++){const observed={...records[i]},expected={...ends[0].file_records[i]};delete observed.kind;delete observed.chunks;if(JSON.stringify(observed)!==JSON.stringify(expected))throw Error("inventory");}
 return {status:"EXACT_SAME_JOB_ORIGINAL_STDOUT_DECODED",files_exported:files.length,files_planned:20,raw_bytes:total,frames:frames.length,records,files,begin:beginnings[0],end:ends[0]};
}
