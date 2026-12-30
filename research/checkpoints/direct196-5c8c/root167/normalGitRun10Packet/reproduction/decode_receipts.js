function decodeReceipts(log,H,B,expected) {
 const prefix="P196_GIT_MAINTENANCE_RECEIPT_";
 const records={}; const frames=[]; let set=null; let rawTotal=0;
 function b64(s) {if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid base64");const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",n=s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0),a=new Uint8Array(n);let p=0;for(let i=0;i<s.length;i+=4){const v=(abc.indexOf(s[i])<<18)|(abc.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:abc.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:abc.indexOf(s[i+3]));if(p<n)a[p++]=v>>>16;if(p<n)a[p++]=(v>>>8)&255;if(p<n)a[p++]=v&255;}if(B.base64(a)!==s)throw Error("Noncanonical base64");return a;}
 for(const line of log.split("\n")) {
  const at=line.indexOf(prefix); if(at<0)continue;
  const framed=line.slice(at).replace(/\r$/,""); frames.push(framed);
  const s=framed.indexOf(" "),kind=framed.slice(prefix.length,s),obj=JSON.parse(framed.slice(s+1));
  if(kind==="BEGIN"){if(records[obj.name])throw Error("Duplicate begin");if(obj.run_id!==expected.run_id||obj.head!==expected.head)throw Error("Wrong actual run/head");if(obj.bytes>524288||obj.chunks<1)throw Error("Bounds");records[obj.name]={begin:obj,chunks:[],end:null};}
  else if(kind==="CHUNK"){const r=records[obj.name];if(!r||r.end)throw Error("Unexpected chunk");if(obj.index!==r.chunks.length||obj.data.length>3072)throw Error("Chunk sequence/size");r.chunks.push(obj.data);}
  else if(kind==="END"){const r=records[obj.name];if(!r||r.end)throw Error("Unexpected end");r.end=obj;}
  else if(kind==="SET"){if(set)throw Error("Duplicate set");set=obj;}else throw Error("Unknown frame");
 }
 const files=[];
 for(const [name,r] of Object.entries(records)){if(!r.end||r.chunks.length!==r.begin.chunks)throw Error("Incomplete");const encoded=r.chunks.join("");if(encoded.length!==r.begin.base64_characters)throw Error("Length");const bytes=b64(encoded),body=B.utf8Text(bytes),pin=H.pin(body);if(H.utf8(body).length!==bytes.length)throw Error("UTF8");for(const key of ["bytes","sha256","git_blob"])if(pin[key]!==r.begin[key]||pin[key]!==r.end[key])throw Error("Pin mismatch "+name+" "+key);files.push({name,body,pin,object:JSON.parse(body),chunks:r.chunks.length});rawTotal+=pin.bytes;}
 const frameBytes=H.utf8(frames.filter(x=>!x.startsWith(prefix+"SET ")).map(x=>x+"\n").join("")).length;
 if(!set||set.files!==files.length||set.raw_bytes!==rawTotal||set.frame_bytes!==frameBytes||rawTotal>2097152)throw Error("Set totals mismatch");
 return {expected,files,set,frameBytes,log_pin:H.pin(log),status:"COMPLETE_EXACT_ORIGINAL_RECEIPTS"};
}
return decodeReceipts;