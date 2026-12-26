function decodeConsole(raw,decodeBase64,binarySHA256,textSHA256){
  const frames=[];
  for(const line of raw.split("\n")){
    const m=line.match(/P196_R91_Q5_NINE_ROWS_R1_BYTES_V1 ([A-Z_]+) (\{.*\})$/);
    if(m)frames.push({event:m[1],value:JSON.parse(m[2])});
  }
  const require=(ok,msg)=>{if(!ok)throw Error(msg)};
  require(frames.filter(x=>x.event==="BEGIN").length===1,"unique BEGIN");
  require(frames.filter(x=>x.event==="END").length===1,"unique END");
  const files={},statuses={};let active=null,checks=2;
  for(const f of frames){
    const v=f.value;
    if(f.event==="FILE_BEGIN"){
      require(active===null&&!files[v.path]&&!statuses[v.path],"unique file begin");
      require(v.status==="EXACT"&&v.encoding==="base64"&&v.chunk_bytes===32768,"exact file header");
      active={begin:v,chunks:[]};checks+=2;
    }else if(f.event==="CHUNK"){
      require(active&&v.path===active.begin.path,"chunk belongs to open file");
      require(v.index===active.chunks.length&&v.chunks===active.begin.chunks,"chunk index/count");
      const data=decodeBase64(v.data_base64);
      require(data.length===v.bytes&&binarySHA256(data)===v.sha256,"chunk bytes/hash");
      active.chunks.push(v);checks+=3;
    }else if(f.event==="FILE_END"){
      require(active&&v.path===active.begin.path,"file end belongs to open file");
      const h=active.begin;require(v.status==="EXACT"&&v.bytes===h.bytes&&v.sha256===h.sha256&&v.chunks===h.chunks,"end header identity");
      require(active.chunks.length===h.chunks,"complete file chunks");
      const bytes=active.chunks.map(x=>decodeBase64(x.data_base64)).join("");
      require(bytes.length===h.bytes&&binarySHA256(bytes)===h.sha256,"whole file bytes/hash");
      let text=null;if(!v.path.endsWith(".olean"))text=decodeURIComponent(escape(bytes));
      files[v.path]={bytes:h.bytes,sha256:h.sha256,text,base64_chunks:active.chunks.map(x=>x.data_base64),begin:h,end:v};
      active=null;checks+=4;
    }else if(f.event==="FILE_STATUS"){
      require(active===null&&!files[v.path]&&!statuses[v.path],"unique absent member");
      statuses[v.path]=v;checks++;
    }else require(f.event==="BEGIN"||f.event==="END","recognized frame kind");
  }
  require(active===null,"no unfinished file");checks++;
  const footer=frames.find(x=>x.event==="END").value;
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  require(textSHA256(JSON.stringify(canon(footer.members)))===footer.members_sha256,"inventory hash");checks++;
  require(footer.members.length===46&&Object.keys(files).length+Object.keys(statuses).length===46,"complete allowlist");checks++;
  require(new Set(footer.members.map(x=>x.path)).size===46,"unique inventory");checks++;
  for(const m of footer.members){
    if(m.status==="EXACT")require(files[m.path]&&files[m.path].bytes===m.bytes&&files[m.path].sha256===m.sha256,"inventory exact member");
    else require(statuses[m.path]&&statuses[m.path].status===m.status,"inventory absent member");
    checks++;
  }
  require(Object.values(files).reduce((a,f)=>a+f.bytes,0)===footer.exported_raw_bytes,"total exact bytes");checks++;
  return {schema:"p196-console-custody-decoded-v1",checks,frames,files,statuses,footer};
}