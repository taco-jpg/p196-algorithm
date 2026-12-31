function freeCenterInputExportReader(log){
 const H=eval(load("RootRecoveryUtilitiesSource")),same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function bytes64(s){if(s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("invalid base64");const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",pad=s.endsWith("==")?2:s.endsWith("=")?1:0,b=new Uint8Array(s.length/4*3-pad);let k=0;for(let i=0;i<s.length;i+=4){const q=[a.indexOf(s[i]),a.indexOf(s[i+1]),s[i+2]==="="?0:a.indexOf(s[i+2]),s[i+3]==="="?0:a.indexOf(s[i+3])];b[k++]=(q[0]<<2)|(q[1]>>4);if(k<b.length)b[k++]=((q[1]&15)<<4)|(q[2]>>2);if(k<b.length)b[k++]=((q[2]&3)<<6)|q[3];}return b;}
 function decode(b){let s="";for(let i=0;i<b.length;i+=8192)s+=String.fromCharCode(...b.slice(i,i+8192));return decodeURIComponent(escape(s));}
 const fs=new Map(),lines=[];let complete=null;
 for(const raw of log.split("\n")){const line=raw.replace(/^\uFEFF?\d{4}-\d\d-\d\dT[^ ]+ /,"");if(!line.startsWith("{"))continue;let r;try{r=JSON.parse(line);}catch{continue;}if(!String(r.record).startsWith("ROOT197_FREECENTER_INPUT_"))continue;lines.push(line);
  if(r.record==="ROOT197_FREECENTER_INPUT_MISSING")throw Error("missing exported file "+r.name);
  if(r.record==="ROOT197_FREECENTER_INPUT_BEGIN"){if(fs.has(r.name)||!Number.isInteger(r.chunks)||r.chunks<1)throw Error("file begin mismatch");fs.set(r.name,{begin:r,parts:[],end:null});}
  if(r.record==="ROOT197_FREECENTER_INPUT_CHUNK"){const f=fs.get(r.name);if(!f||f.end||r.index!==f.parts.length||r.chunks!==f.begin.chunks)throw Error("file chunk sequence");f.parts.push(r.data);}
  if(r.record==="ROOT197_FREECENTER_INPUT_END"){const f=fs.get(r.name);if(!f||f.end||r.chunks!==f.begin.chunks||f.parts.length!==r.chunks||!same(r.pin,f.begin.pin))throw Error("file end mismatch");f.end=r;}
  if(r.record==="ROOT197_FREECENTER_INPUT_COMPLETE"){if(complete)throw Error("duplicate complete");complete=r;}
 }
 const names=["DERIVATION.json","RESULT.json","transport/INPUT_TRANSPORT.json","transport/ARTIFACT_METADATA.json","evidence/preentry/ACTIVATION_BOUND.json","evidence/preentry/ACTIVATION.json","evidence/PREPARATION_START.json"];
 if(fs.size!==names.length||!complete||names.some(n=>!fs.has(n)))throw Error("incomplete data derivation export");
 const files=[];for(const name of names){const f=fs.get(name);if(!f.end)throw Error("missing end");const b=bytes64(f.parts.join("")),p={git_blob:H.objectHash("blob",b),bytes:b.length,sha256:H.sha256(b)};if(!same(p,f.begin.pin))throw Error("full bytes mismatch "+name);const text=decode(b);if(!same(H.textPin(text),p))throw Error("UTF8 round trip");files.push({name,pin:p,text,data:JSON.parse(text)});}
 const derivation=files[0].data,result=files[1].data;
 if(result.status!=="DERIVED_EXACT_INPUTS_NO_SOLVER"||complete.status!==result.status||complete.solver_calls!==0||!same(complete.derivation_pin,files[0].pin)||!same(result.derivation_pin,files[0].pin)||!same(complete.cnf_pin,result.cnf_pin))throw Error("complete result mismatch");
 if(derivation.schema!=="p196.n50-free-center-head6.derivation.v1"||derivation.status!=="EXACT_ORIGINAL_PREFIX_PLUS_HEAD5")throw Error("derivation schema/status");
 return{files,derivation,result,complete,exportText:lines.join("\n")+"\n"};
}
