function parseFrames(log,H){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",open=new Map(),frames=[];
 function decode(s){let n=0,bits=0,bytes=[];for(const ch of s.replace(/=+$/,"")){const v=alphabet.indexOf(ch);if(v<0)throw Error("Bad base64");n=(n<<6)|v;bits+=6;if(bits>=8){bits-=8;bytes.push((n>>bits)&255);}}return decodeURIComponent(bytes.map(x=>"%"+x.toString(16).padStart(2,"0")).join(""));}
 for(const line of log.split("\n")){let k=line.indexOf("FFBA_EVIDENCE_");if(k<0)continue;const s=line.slice(k),j=s.indexOf(" "),type=s.slice(0,j),o=JSON.parse(s.slice(j+1));
 if(type==="FFBA_EVIDENCE_FRAME"){if(open.has(o.label))throw Error("Duplicate open frame");open.set(o.label,{header:o,chunks:[]});}
 else if(type==="FFBA_EVIDENCE_CHUNK"){const f=open.get(o.label);if(!f)throw Error("Chunk without frame");f.chunks.push(o);}
 else if(type==="FFBA_EVIDENCE_END"){const f=open.get(o.label);if(!f)throw Error("End without frame");let offset=0,raw="";for(const c of f.chunks){if(c.offset!==offset)throw Error("Noncontiguous chunks");const decoded=decode(c.base64);raw+=decoded;offset+=H.fileIdentity(decoded).bytes;}const identity={...H.fileIdentity(raw),git_blob:H.gitBlobSha(raw)};for(const p of [f.header.published,o.published])for(const key of ["bytes","sha256","git_blob"])if(p[key]!==identity[key])throw Error("Frame identity differs");frames.push({label:o.label,header:f.header,end:o,raw,identity});open.delete(o.label);}}
 if(open.size)throw Error("Unclosed frames");return frames;
}