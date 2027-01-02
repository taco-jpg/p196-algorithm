function parseNativeEvidenceFrames(log){
 const frames={},open=new Map();let total=0;
 for(const line of log.split("\n")){
  const match=line.match(/\bFFBA_EVIDENCE_(FRAME|CHUNK|END) (.+)$/);if(!match)continue;
  const kind=match[1],v=JSON.parse(match[2]),label=v.label;
  if(typeof label!=="string"||!/^[A-Za-z0-9_./-]+$/.test(label))throw Error("Invalid frame label");
  if(kind==="FRAME"){
   if(frames[label]||open.has(label))throw Error("Duplicate frame "+label);
   if(v.status!=="BEGIN"||v.encoding!=="base64"||v.chunk_bytes!==12288)throw Error("Incomplete or unsupported frame "+label);
   open.set(label,{descriptor:v,bytes:[]});
  }else if(kind==="CHUNK"){
   const f=open.get(label);if(!f||v.offset!==f.bytes.length)throw Error("Frame offset "+label);
   const b=decode64(v.base64);if(b.length<1||b.length>12288)throw Error("Frame chunk bound "+label);
   for(const n of b)f.bytes.push(n);total+=b.length;if(total>16*1024*1024)throw Error("Frame aggregate bound");
  }else{
   const f=open.get(label);if(!f)throw Error("End without begin "+label);
   const identity=binaryIdentity(f.bytes);
   if(!sameIdentity(identity,f.descriptor.published)||!sameIdentity(identity,v.published))throw Error("Frame identity "+label);
   if(f.descriptor.exact&&!sameIdentity(identity,f.descriptor.original))throw Error("Exact original frame mismatch "+label);
   const raw=utf8Text(f.bytes);frames[label]={descriptor:f.descriptor,identity,raw};open.delete(label);
  }
 }
 if(open.size)throw Error("Unterminated frames");return frames;
}