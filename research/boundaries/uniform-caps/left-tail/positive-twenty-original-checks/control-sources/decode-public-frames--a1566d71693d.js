function decodeEvidenceFrames(logText, identify) {
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function b64(s) {
    if(typeof s!=="string"||s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid canonical base64");
    const out=[];
    for(let i=0;i<s.length;i+=4){
      const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);
      if(s[i+2]==="="&&(b&15))throw Error("Nonzero base64 padding");
      if(s[i+3]==="="&&s[i+2]!=="="&&(c&3))throw Error("Nonzero base64 padding");
      out.push((a<<2)|(b>>4));if(s[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(s[i+3]!=="=")out.push(((c&3)<<6)|d);
    }
    return out;
  }
  function utf8(bytes) {return decodeURIComponent(bytes.map(x=>"%"+x.toString(16).padStart(2,"0")).join(""));}
  function same(a,b) {return !!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;}
  const frames=[],omissions=[],events=[],labels=new Set();let current=null,total=0;
  const lines=logText.split("\n");
  for(let n=0;n<lines.length;n++){
    const body=lines[n].replace(/^\uFEFF?\d{4}-\d{2}-\d{2}T[0-9:.]+Z /,"");
    if(body.startsWith("FFBA_EVIDENCE_FRAME ")){
      if(current)throw Error("Nested frame");
      const d=JSON.parse(body.slice("FFBA_EVIDENCE_FRAME ".length));
      if(!/^[A-Za-z0-9_./-]+$/.test(d.label)||d.label.split("/").includes("..")||labels.has(d.label))throw Error("Invalid or duplicate label");
      labels.add(d.label);
      if(d.status==="BOUNDED_FRAME_OMITTED_ARTIFACT_REQUIRED"){omissions.push({descriptor:d,line:n+1});continue;}
      if(d.status!=="BEGIN"||d.encoding!=="base64"||d.chunk_bytes!==12288||!Number.isInteger(d.published.bytes)||d.published.bytes<0||d.published.bytes>4*1024*1024)throw Error("Invalid frame descriptor");
      current={descriptor:d,start_line:n+1,bytes:[],chunks:[]};
    } else if(body.startsWith("FFBA_EVIDENCE_CHUNK ")){
      if(!current)throw Error("Chunk without begin");const c=JSON.parse(body.slice("FFBA_EVIDENCE_CHUNK ".length));
      const bytes=b64(c.base64);
      if(c.label!==current.descriptor.label||c.offset!==current.bytes.length||bytes.length===0||bytes.length>12288||current.bytes.length+bytes.length>current.descriptor.published.bytes)throw Error("Chunk binding or bounds");
      current.bytes.push(...bytes);current.chunks.push({offset:c.offset,bytes:bytes.length,line:n+1});
    } else if(body.startsWith("FFBA_EVIDENCE_END ")){
      if(!current)throw Error("End without begin");const e=JSON.parse(body.slice("FFBA_EVIDENCE_END ".length));
      const text=utf8(current.bytes),id=identify(text);
      if(e.label!==current.descriptor.label||!same(id,current.descriptor.published)||!same(id,e.published)||id.bytes!==current.bytes.length)throw Error("Frame byte/hash mismatch");
      if(current.descriptor.exact&&!same(id,current.descriptor.original))throw Error("Exact frame original mismatch");
      for(let k=0;k<current.chunks.length-1;k++)if(current.chunks[k].bytes!==12288)throw Error("Short nonterminal chunk");
      total+=id.bytes;if(total>16*1024*1024)throw Error("Aggregate frame bound");
      frames.push({label:e.label,text,identity:id,descriptor:current.descriptor,end:e,source_start_line:current.start_line,source_end_line:n+1,chunks:current.chunks});current=null;
    } else if(/^FFBA_[A-Z0-9_]+ /.test(body)){
      const k=body.indexOf(" ");events.push({kind:body.slice(0,k),value:JSON.parse(body.slice(k+1)),line:n+1});
    }
  }
  if(current)throw Error("Unterminated frame");
  return {frames,omissions,events,total_decoded_bytes:total,log_lines:lines.length};
}
