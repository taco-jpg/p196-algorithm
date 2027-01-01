function parseEvidenceFrames(raw,H,B){
const frames=[];let cur=null;
const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
for(const line of raw.split("\n")){
 const m=line.match(/FFBA_EVIDENCE_(FRAME|CHUNK|END) (.*)$/);if(!m)continue;const d=JSON.parse(m[2]);
 if(m[1]==="FRAME"){if(cur)throw Error("Nested evidence frame");if(d.status!=="BEGIN"||d.encoding!=="base64"||d.chunk_bytes!==12288||!d.label)throw Error("Frame header");cur={header:d,bytes:[],chunks:0};}
 else if(m[1]==="CHUNK"){if(!cur||d.label!==cur.header.label||d.offset!==cur.bytes.length)throw Error("Chunk ordering");const a=B.decodeBase64Strict(d.base64);if(a.length>cur.header.chunk_bytes)throw Error("Oversize chunk");cur.bytes.push(...a);cur.chunks++;}
 else{if(!cur||d.label!==cur.header.label)throw Error("Frame end mismatch");const a=cur.bytes,identity={bytes:a.length,sha256:H.sha256Bytes(a),git_blob:H.sha1Bytes(H.utf8Bytes("blob "+a.length+"\0").concat(a))};if(!same(identity,cur.header.published)||!same(identity,d.published))throw Error("Published frame identity mismatch");if(cur.header.exact&&(!same(identity,cur.header.original)||cur.header.redactions!==0))throw Error("Exact original frame mismatch");const text=decodeURIComponent(a.map(x=>"%"+x.toString(16).padStart(2,"0")).join(""));if(H.fileIdentity(text).sha256!==identity.sha256)throw Error("UTF-8 roundtrip");frames.push({label:d.label,raw:text,identity,header:cur.header,end:d,chunks:cur.chunks});cur=null;}
}if(cur)throw Error("Unfinished evidence frame");return frames;
}