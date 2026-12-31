
function decodeOriginalEvidence(log, identity) {
  function b64(s) {
    if (!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s)) throw Error("Invalid base64");
    const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    const out=[];
    for(let i=0;i<s.length;i+=4) {
      const a=chars.indexOf(s[i]),b=chars.indexOf(s[i+1]),c=s[i+2]==="="?0:chars.indexOf(s[i+2]),d=s[i+3]==="="?0:chars.indexOf(s[i+3]);
      if(s[i+2]==="="&&(b&15)!==0 || s[i+3]==="="&&s[i+2]!=="="&&(c&3)!==0) throw Error("Noncanonical base64");
      const n=(a<<18)|(b<<12)|(c<<6)|d;out.push(n>>>16&255);
      if(s[i+2]!=="=")out.push(n>>>8&255);
      if(s[i+3]!=="=")out.push(n&255);
    } return out;
  }
  function utf8(bytes) { return decodeURIComponent(bytes.map(x=>"%"+x.toString(16).padStart(2,"0")).join("")); }
  function same(a,b){ return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob; }
  const frames=[],active=new Map(),labels=new Set(),events=[],markerLines=[];
  const lines=log.split(/\r?\n/);
  for(let lineIndex=0;lineIndex<lines.length;lineIndex++){
    const line=lines[lineIndex];
    const m=line.match(/^\S+Z (FFBA_[A-Z_]+) (\{.*\})$/);
    if(!m)continue;
    const event={line:lineIndex+1,type:m[1],value:JSON.parse(m[2])};
    events.push(event);
    if(!["FFBA_EVIDENCE_FRAME","FFBA_EVIDENCE_CHUNK","FFBA_EVIDENCE_END"].includes(m[1]))continue;
    markerLines.push(lineIndex+1);
    const v=event.value;
    if(m[1]==="FFBA_EVIDENCE_FRAME"){
      if(v.status!=="BEGIN")throw Error("Evidence frame omitted: "+v.label);
      if(v.encoding!=="base64"||v.chunk_bytes!==12288||labels.has(v.label)||active.has(v.label))throw Error("Invalid/duplicate frame begin");
      active.set(v.label,{descriptor:v,chunks:[],bytes:[],begin_line:lineIndex+1});
    }else if(m[1]==="FFBA_EVIDENCE_CHUNK"){
      const f=active.get(v.label);if(!f||v.offset!==f.bytes.length)throw Error("Missing/misordered frame chunk");
      const bytes=b64(v.base64);if(bytes.length>12288||bytes.length===0)throw Error("Invalid chunk length");
      f.chunks.push({offset:v.offset,bytes:bytes.length,line:lineIndex+1});f.bytes.push(...bytes);
    }else{
      const f=active.get(v.label);if(!f)throw Error("Missing frame begin");
      const text=utf8(f.bytes),id=identity(text);
      if(!same(id,f.descriptor.published)||!same(id,v.published)||f.bytes.length!==id.bytes)throw Error("Frame published identity mismatch: "+v.label);
      if(f.descriptor.exact&&(!same(id,f.descriptor.original)||f.descriptor.redactions!==0))throw Error("False exact-frame claim");
      frames.push({label:v.label,text,identity:id,descriptor:f.descriptor,chunks:f.chunks,begin_line:f.begin_line,end_line:lineIndex+1});
      labels.add(v.label);active.delete(v.label);
    }
  }
  if(active.size)throw Error("Incomplete original evidence frames");
  return {frames,events,marker_count:markerLines.length,decoded_bytes:frames.reduce((n,f)=>n+f.identity.bytes,0),
          exact_frames:frames.filter(f=>f.descriptor.exact).length,omitted_frames:0,incomplete_frames:0};
}
