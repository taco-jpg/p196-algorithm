function decodeCatalogLogs(log, expected, hashes) {
  const MARKER = "P196_MAINTENANCE_BULK_V1 ";
  function need(ok, message) { if (!ok) throw new Error(message); }
  function identity(bytes) { const p=hashes.pin(bytes); return {bytes:p.bytes,sha256:p.sha256,git_blob:p.blob}; }
  function exact(bytes, p) { need(JSON.stringify(identity(bytes))===JSON.stringify({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}),"Whole identity mismatch"); }
  function base64(text) {
    need(typeof text==="string" && text.length%4===0 && /^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text),"Invalid base64");
    const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    const n=text.length/4*3-(text.endsWith("==")?2:text.endsWith("=")?1:0),out=new Uint8Array(n);
    let k=0;
    for(let i=0;i<text.length;i+=4){const a=alphabet.indexOf(text[i]),b=alphabet.indexOf(text[i+1]),c=text[i+2]==="="?0:alphabet.indexOf(text[i+2]),d=text[i+3]==="="?0:alphabet.indexOf(text[i+3]);const v=(a<<18)|(b<<12)|(c<<6)|d;
      if(k<n)out[k++]=(v>>>16)&255;if(k<n)out[k++]=(v>>>8)&255;if(k<n)out[k++]=v&255;
    }
    return out;
  }
  function utf8(bytes) { let s="";for(const b of bytes)s+="%"+b.toString(16).padStart(2,"0");return decodeURIComponent(s); }
  function lzw16(data, length) {
    need(Number.isSafeInteger(length)&&length>=0&&length<=128*1024*1024,"Raw bound");
    need(data.length>=4&&data.length%2===0&&data[0]===1&&data[1]===0,"Initial CLEAR missing");
    let table=[],previous=null,offset=0,ended=false;const out=new Uint8Array(length);
    for(let i=0;i<data.length;i+=2){
      const code=(data[i]<<8)|data[i+1];
      if(code===256){table=Array.from({length:256},(_,j)=>Uint8Array.of(j));table.push(null,null);previous=null;continue;}
      if(code===257){need(i+2===data.length,"Bytes after END");ended=true;break;}
      let entry;
      if(code<table.length){entry=table[code];need(entry instanceof Uint8Array,"Reserved dictionary code");}
      else{need(code===table.length&&previous!==null,"Unknown LZW code");entry=new Uint8Array(previous.length+1);entry.set(previous);entry[previous.length]=previous[0];}
      need(offset+entry.length<=out.length,"Decoded length overflow");out.set(entry,offset);offset+=entry.length;
      if(previous!==null&&table.length<65536){const add=new Uint8Array(previous.length+1);add.set(previous);add[previous.length]=entry[0];table.push(add);}
      previous=entry;
    }
    need(ended&&offset===length,"Missing END or wrong decoded length");return out;
  }
  const frames=[];
  for(const line of log.split("\n")){const i=line.indexOf(MARKER);if(i>=0)frames.push(JSON.parse(line.slice(i+MARKER.length)));}
  need(frames.length>=2&&frames[0].tag==="BEGIN"&&frames.at(-1).tag==="END","Incomplete carrier stream");
  need(frames.filter(x=>x.tag==="BEGIN").length===1&&frames.filter(x=>x.tag==="END").length===1,"Duplicate carrier boundary");
  const begin=frames[0],rawIndex=base64(begin.index_base64);exact(rawIndex,begin.index);
  const index=JSON.parse(utf8(rawIndex));
  need(index.schema==="p196.catalog-carriers.v1","Wrong carrier schema");
  need(index.run_id===expected.run_id&&index.run_attempt===expected.run_attempt&&index.commit===expected.commit,"Wrong run, attempt or commit");
  need(index.proof_actions===0&&index.provider_binary_reads===0&&index.ref_mutations===0,"Unexpected operation scope");
  need(index.max_transport_bytes===16*1024*1024&&index.max_raw_bytes===128*1024*1024&&index.chunk_characters===12000,"Unexpected bounds");
  need(Array.isArray(index.entries)&&index.entries.length<=15&&Array.isArray(index.omitted),"Invalid file inventory");
  const allowed=new Set(expected.declared_outputs.map(p=>"generated_files/"+p));allowed.add("generated.diff");
  const names=new Set(),files={};let cursor=1,transportTotal=0,rawTotal=0,chunkTotal=0;
  for(let id=0;id<index.entries.length;id++){
    const row=index.entries[id];need(row.id===id&&allowed.has(row.path)&&!names.has(row.path),"Unexpected or duplicate path");names.add(row.path);
    need(!row.path.startsWith("/")&&!row.path.split("/").includes("..")&&!row.path.includes("\\"),"Unsafe path");
    need(Number.isSafeInteger(row.chunks)&&row.chunks>=0&&row.chunks<=2000&&Number.isSafeInteger(row.encoded_bytes),"Chunk bound");
    let encoded="";
    for(let part=0;part<row.chunks;part++){
      const f=frames[cursor++];need(f&&f.tag==="CHUNK"&&f.index_git===begin.index.git_blob&&f.file===id&&f.part===part&&f.parts===row.chunks,"Chunk ordering mismatch");
      need(typeof f.data==="string"&&f.data.length<=12000&&hashes.pin(f.data).sha256===f.ascii_sha256,"Chunk identity mismatch");
      encoded+=f.data;chunkTotal++;
    }
    need(encoded.length===row.encoded_bytes,"Encoded length mismatch");
    const transport=base64(encoded);exact(transport,row.transport);transportTotal+=transport.length;
    need(transportTotal<=index.max_transport_bytes,"Transport bound");
    const raw=row.codec==="RAW"?transport:row.codec==="LZW16_BE_CLEAR256_END257"?lzw16(transport,row.raw.bytes):null;
    need(raw!==null,"Unknown codec");exact(raw,row.raw);rawTotal+=raw.length;need(rawTotal<=index.max_raw_bytes,"Raw total bound");files[row.path]=raw;
  }
  need(cursor===frames.length-1,"Unexpected extra frames");
  const end=frames[cursor];need(JSON.stringify(end.index)===JSON.stringify(begin.index)&&end.files===index.entries.length&&end.chunks===chunkTotal&&end.transport_bytes===transportTotal&&end.omitted_files===index.omitted.length,"Terminal totals mismatch");
  for(const row of index.omitted){need(allowed.has(row.path)&&!names.has(row.path),"Invalid omission");names.add(row.path);}
  need(new Set(index.all_changed_output_paths).size===index.all_changed_output_paths.length&&index.all_changed_output_paths.every(p=>expected.declared_outputs.includes(p)),"Unexpected catalog output");
  for(const p of index.all_changed_output_paths)need(names.has("generated_files/"+p),"Missing changed output or omission");
  return {index,index_pin:begin.index,files,all_changed_outputs_recovered:index.all_changed_output_paths.every(p=>Object.hasOwn(files,"generated_files/"+p))};
}
