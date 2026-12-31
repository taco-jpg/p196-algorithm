
  function decodeFirstShardDiagnostic(log,E,policyText){
    const C=policyAndExpectation(policyText,E,false),p=parseJob(log,E,C);
    need(p.index===0&&!p.incomplete&&p.manifest_text!==null,"complete original first shard required");
    const M=manifestCheck(p.manifest_text,E,C),sr=M.shards[0];
    need(same(p.header.shard,sr),"first shard equals complete manifest");
    const raw=fromBase64(p.wire,sr.bytes);equalPin(identity(raw),pickPin(sr),"complete first shard");
    const s=uniqueJSON(asciiText(raw),"first shard");
    exactKeys(s,["schema","source_run","source_artifact","source_zip_sha256","policy","chunks"],"first shard");
    need(s.schema==="p196.terminal.original-member-chunks.v1"&&s.source_run===C.P.original.run_id&&s.source_artifact===C.P.original.artifact_id&&s.source_zip_sha256===C.P.original.artifact_sha256&&same(s.policy,E.policy),"first shard original binding");
    need(Array.isArray(s.chunks)&&s.chunks.length===sr.chunks,"first shard exact chunk count");
    const sequence=[];for(const m of M.members)for(let i=0;i<m.chunks;i++)sequence.push({path:m.path,index:i});
    const wanted=["RESULT.json","logs/checkpoints-write.log"],files=new Map(),counts=new Map();
    for(const path of wanted){need(C.members.has(path),"exact diagnostic selected");files.set(path,new Uint8Array(C.members.get(path).bytes));counts.set(path,0);}
    for(let i=0;i<s.chunks.length;i++){
      const c=s.chunks[i],entry=sequence[i];
      exactKeys(c,["path","index","count","offset","original_member","raw_chunk","gzip_chunk","data"],"first shard chunk");
      need(!!entry&&c.path===entry.path&&c.index===entry.index,"first shard complete producer sequence");
      safePath(c.path);need(C.members.has(c.path),"only frozen selected members");
      const m=C.members.get(c.path),n=Math.max(1,Math.ceil(m.bytes/HARD.raw_chunk_bytes));
      need(c.count===n&&c.offset===c.index*HARD.raw_chunk_bytes,"exact first-shard chunk geometry");
      pinShape(c.original_member,HARD.zip_member_bytes,"first-shard member pin");equalPin(c.original_member,pickPin(m),"first-shard member");
      pinShape(c.raw_chunk,HARD.raw_chunk_bytes,"first-shard raw chunk");
      need(c.raw_chunk.bytes===Math.min(HARD.raw_chunk_bytes,m.bytes-c.offset),"exact raw chunk size");
      pinShape(c.gzip_chunk,3*MiB,"first-shard gzip pin");
      if(!files.has(c.path))continue;
      const compressed=fromBase64(c.data,c.gzip_chunk.bytes);equalPin(identity(compressed),c.gzip_chunk,"whole diagnostic gzip");
      const piece=producerGunzip(compressed,c.raw_chunk.bytes);equalPin(identity(piece),c.raw_chunk,"whole diagnostic raw chunk");
      files.get(c.path).set(piece,c.offset);counts.set(c.path,counts.get(c.path)+1);
    }
    for(const path of wanted){const m=C.members.get(path);need(counts.get(path)===Math.max(1,Math.ceil(m.bytes/HARD.raw_chunk_bytes)),"every diagnostic chunk present");equalPin(identity(files.get(path)),pickPin(m),"whole original diagnostic member");}
    originalResultCheck(files,C);
    return {schema:"p196.run12.original-first-shard-diagnostic.v1",status:"EXACT_TWO_ORIGINAL_DIAGNOSTIC_MEMBERS",full39_custody:false,original:C.P.original,relay_run_id:E.relay_run_id,relay_commit:E.relay_commit,policy:E.policy,activation_manifest:E.activation_manifest,bundle_manifest:E.bundle_manifest,manifest_text:p.manifest_text,verified_shard:sr,job_id:p.job_id,log_pin:p.log_pin,files:wanted.map(path=>({path,pin:pickPin(C.members.get(path)),data:files.get(path)})),qualification:"Only the complete original RESULT and checkpoints-write log are reconstructed and whole-hash verified here. All39 original-member custody remains pending; no original maintenance success or native acceptance is inferred."};
  }
