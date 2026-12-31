function(logText,identity){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function b64(s){if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid base64");const out=[];for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);const n=(a<<18)|(b<<12)|(c<<6)|d;out.push((n>>16)&255);if(s[i+2]!=="=")out.push((n>>8)&255);if(s[i+3]!=="=")out.push(n&255);}return out;}
 const frames=[],active=new Map(),events=[];
 for(const [i,line] of logText.split(/\r?\n/).entries()){
  const found=line.match(/(?:^|\s)(FFBA_EVIDENCE_FRAME|FFBA_EVIDENCE_CHUNK|FFBA_EVIDENCE_END) (\{.*\})$/);
  if(!found)continue;let v;try{v=JSON.parse(found[2]);}catch{throw Error("Frame JSON line "+(i+1));}
  if(found[1]==="FFBA_EVIDENCE_FRAME"){if(active.has(v.label))throw Error("Overlapping frame "+v.label);const f={ordinal:frames.length+1,first_log_line:i+1,descriptor:v,chunks:[],complete:false};frames.push(f);if(v.status==="BEGIN")active.set(v.label,f);else if(v.status!=="BOUNDED_FRAME_OMITTED_ARTIFACT_REQUIRED")throw Error("Unknown frame status");}
  else if(found[1]==="FFBA_EVIDENCE_CHUNK"){const f=active.get(v.label);if(!f)throw Error("Orphan chunk");const bytes=b64(v.base64);const expected=f.chunks.reduce((n,c)=>n+c.bytes.length,0);if(v.offset!==expected)throw Error("Noncontiguous frame chunks");f.chunks.push({offset:v.offset,bytes});}
  else{const f=active.get(v.label);if(!f)throw Error("Orphan frame end");const bytes=f.chunks.flatMap(c=>c.bytes);if(bytes.length>4194304)throw Error("Frame cap");const text=decodeURIComponent(bytes.map(x=>"%"+x.toString(16).padStart(2,"0")).join(""));const id=identity(text);
   for(const k of ["bytes","sha256","git_blob"])if(id[k]!==f.descriptor.published[k]||id[k]!==v.published[k])throw Error("Published frame identity "+k);
   if(f.descriptor.exact)for(const k of ["bytes","sha256","git_blob"])if(id[k]!==f.descriptor.original[k])throw Error("Exact original frame identity "+k);
   f.identity=id;f.text=text;f.complete=true;f.last_log_line=i+1;delete f.chunks;active.delete(v.label);
  }
 }
 return{frames,unfinished:[...active.keys()],complete_count:frames.filter(f=>f.complete).length,omitted_count:frames.filter(f=>f.descriptor.status==="BOUNDED_FRAME_OMITTED_ARTIFACT_REQUIRED").length,decoded_bytes:frames.filter(f=>f.complete).reduce((n,f)=>n+f.identity.bytes,0),log_identity:identity(logText)};
}