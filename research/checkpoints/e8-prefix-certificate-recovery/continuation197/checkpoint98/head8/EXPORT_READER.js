function head8InputReader(log){
const H=eval(load("RootRecoveryUtilitiesSource")),same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function bytes64(s){
  if(s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("invalid base64");
  const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",pad=s.endsWith("==")?2:s.endsWith("=")?1:0,out=new Uint8Array(s.length/4*3-pad);let k=0;
  for(let i=0;i<s.length;i+=4){const a=alpha.indexOf(s[i]),b=alpha.indexOf(s[i+1]),c=s[i+2]==="="?0:alpha.indexOf(s[i+2]),d=s[i+3]==="="?0:alpha.indexOf(s[i+3]);out[k++]=(a<<2)|(b>>4);if(k<out.length)out[k++]=((b&15)<<4)|(c>>2);if(k<out.length)out[k++]=((c&3)<<6)|d;}return out;
 }
 function utf8(b){let s="";for(let i=0;i<b.length;i+=8192)s+=String.fromCharCode(...b.slice(i,i+8192));return decodeURIComponent(escape(s));}
 const pin=b=>({git_blob:H.objectHash("blob",b),bytes:b.length,sha256:H.sha256(b)});

const prefix="ROOT197_HEAD8_INPUT_",fs=new Map(),records=[];let complete=null;
for(const raw of log.split("\n")){const line=raw.replace(/^\uFEFF?\d{4}-\d\d-\d\dT[^ ]+ /,"");if(!line.startsWith("{"))continue;let r;try{r=JSON.parse(line);}catch{continue;}if(typeof r.record!=="string"||!r.record.startsWith(prefix))continue;records.push(line);
if(r.record===prefix+"BEGIN"){if(fs.has(r.name)||!Number.isInteger(r.chunks)||r.chunks<1)throw Error("Bad BEGIN");fs.set(r.name,{pin:r.pin,chunks:r.chunks,parts:[],ended:false});}
else if(r.record===prefix+"CHUNK"){const f=fs.get(r.name);if(!f||f.ended||r.chunks!==f.chunks||r.index!==f.parts.length)throw Error("Chunk sequence");f.parts.push(bytes64(r.data));}
else if(r.record===prefix+"END"){const f=fs.get(r.name);if(!f||f.ended||r.chunks!==f.chunks||f.parts.length!==f.chunks||!same(r.pin,f.pin))throw Error("END mismatch");f.ended=true;}
else if(r.record===prefix+"COMPLETE"){if(complete)throw Error("Duplicate COMPLETE");complete=r;}
else if(r.record===prefix+"MISSING")throw Error("Missing original record "+r.name);
else throw Error("Unknown original record");
}
const expected=["DERIVATION.json","RESULT.json","PARENT_DERIVATION.json","transport/INPUT_TRANSPORT.json","transport/ARTIFACT_METADATA.json","transport/PARENT_INPUT_STAGING.json","transport/PARENT_ARTIFACT_METADATA.json","transport/PARENT_ARCHIVE_READ_LATCH.json","evidence/preentry/ACTIVATION_BOUND.json","evidence/preentry/ACTIVATION.json","evidence/PREPARATION_START.json"];
if(fs.size!==expected.length||expected.some(x=>!fs.has(x))||!complete)throw Error("Complete original record coverage");
const files=[];for(const[name,f]of fs){if(!f.ended)throw Error("Incomplete original file");const len=f.parts.reduce((s,b)=>s+b.length,0),b=new Uint8Array(len);let at=0;for(const x of f.parts){b.set(x,at);at+=x.length;}if(!same(pin(b),f.pin))throw Error("Whole original file pin "+name);files.push({path:name,pin:f.pin,text:utf8(b)});}
const get=name=>JSON.parse(files.find(x=>x.path===name).text),derivation=get("DERIVATION.json"),result=get("RESULT.json"),dp=files.find(x=>x.path==="DERIVATION.json").pin;
if(complete.status!=="DERIVED_EXACT_INPUTS_NO_SOLVER"||result.status!==complete.status||!same(dp,result.derivation_pin)||!same(dp,complete.derivation_pin)||!same(derivation.cnf_pin,result.cnf_pin)||!same(result.cnf_pin,complete.cnf_pin))throw Error("Final result joins");
return{files,derivation,result,complete,exportText:records.join("\n")+"\n"};
}
