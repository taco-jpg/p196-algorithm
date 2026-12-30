return function makeSavedLogReassembler(H) {
  const need=(v,c)=>{if(!v)throw Error(c);};
  const match=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(b.git_blob===undefined||a.git_blob===b.git_blob);
  const validPin=p=>p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256)&&(p.git_blob===undefined||/^[0-9a-f]{40}$/.test(p.git_blob));
  const hex=Array.from({length:256},(_,i)=>"%"+i.toString(16).padStart(2,"0"));
  function utf8(data) {
    const out=[]; let start=0;
    while(start<data.length) {
      let end=Math.min(data.length,start+32768);
      while(end<data.length&&(data[end]&192)===128)end--;
      need(end>start,"LOG_UTF8_BOUNDARY");
      const encoded=new Array(end-start);
      for(let i=start;i<end;i++)encoded[i-start]=hex[data[i]];
      try {out.push(decodeURIComponent(encoded.join("")));}
      catch {throw Error("LOG_UTF8_INVALID");}
      start=end;
    }
    return out.join("");
  }
  return function reassemble(rows,whole) {
    need(validPin(whole)&&whole.bytes>0&&whole.bytes<=33554432,"WHOLE_LOG_BOUND");
    need(Array.isArray(rows)&&rows.length>0&&rows.length<=86,"CHUNK_COUNT_BOUND");
    const bytes=new Uint8Array(whole.bytes); let offset=0;
    for(let i=0;i<rows.length;i++) {
      const r=rows[i];
      need(r&&Object.keys(r).sort().join(",")==="encodedIdentity,offset,ordinal,rawIdentity,text","EXACT_CHUNK_FIELDS");
      need(r.ordinal===i&&r.offset===offset,"ORDERED_CHUNK_OFFSET");
      need(validPin(r.rawIdentity)&&r.rawIdentity.bytes>0&&r.rawIdentity.bytes<=393216&&validPin(r.encodedIdentity),"CHUNK_IDENTITIES");
      need(typeof r.text==="string"&&r.text.length<=524288&&r.text.length===4*Math.ceil(r.rawIdentity.bytes/3)&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(r.text),"CANONICAL_BASE64_LAYOUT");
      need(match(H.pin(r.text),r.encodedIdentity),"ENCODED_CHUNK_IDENTITY");
      let raw;try {raw=Uint8Array.fromBase64(r.text,{lastChunkHandling:"strict"});}
      catch {throw Error("CANONICAL_BASE64_BITS");}
      need(match(H.identity(raw),r.rawIdentity),"RAW_CHUNK_IDENTITY");
      need(offset+raw.length<=whole.bytes,"CHUNK_EXCEEDS_WHOLE");
      bytes.set(raw,offset);offset+=raw.length;
    }
    need(offset===whole.bytes,"COMPLETE_LOG_LENGTH");
    const identity=H.identity(bytes);need(match(identity,whole),"WHOLE_LOG_IDENTITY");
    const text=utf8(bytes);need(match(H.pin(text),identity),"EXACT_UTF8_ROUNDTRIP");
    return {text,identity,parts:rows.length};
  };
};
