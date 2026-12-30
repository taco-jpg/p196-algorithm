function decodeA0Consumer25BindingValidationOriginals(log,U,expected) {
  const require=(v,m)=>{if(!v)throw Error("A0 consumer25 binding and current117th validation originals: "+m);};
  const members=["receipts/current-component-binding.json","receipts/host-input-validation.original.json"];
  const normalize=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const equal=(a,b)=>{const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;return JSON.stringify(canon(a))===JSON.stringify(canon(b));};
  require(typeof log==="string"&&typeof expected.source_commit==="string"&&/^[0-9a-f]{40}$/.test(expected.source_commit),"unbound actual input");
  require(Number.isSafeInteger(expected.run_id)&&expected.run_id>0&&expected.attempt===1,"unbound current run");
  const logBytes=U.utf8Encode(log,33554432);require(logBytes.length<=33554432,"LOG exceeds bound");
  U.assertIdentity(U.rawIdentity(logBytes),normalize(expected.log_record),"original job LOG");
  const transfers=new Map(),reports=[];let frameBytes=0,frameCount=0;
  for(const original of log.split(/\r?\n/)){
    const line=original.replace(/^\uFEFF/,"").replace(/^\d{4}-\d{2}-\d{2}T\S+\s/,"");
    const match=/^(A0_CONSUMER25_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT)) (\{.*\})$/.exec(line);
    if(!match)continue;
    frameBytes+=U.utf8Encode(line+"\n").length;frameCount++;
    require(frameBytes<=4194304&&frameCount<=180,"console frame bound");
    const kind=match[2],v=JSON.parse(match[3]);
    if(kind==="EXPORT"){require(reports.length===0,"duplicate export report");reports.push(v);continue;}
    const slot=v.transfer_id-10000000000;
    require(Number.isInteger(slot)&&slot>=0&&slot<2&&v.member===members[slot],"transfer/member identity");
    if(kind==="BEGIN"){
      require(!transfers.has(v.transfer_id),"duplicate BEGIN");
      require(v.schema==="p196-a0-consumer25-host-original-binding-validation-export-v1"&&v.source_commit===expected.source_commit&&v.run_id===String(expected.run_id)&&v.attempt===String(expected.attempt),"BEGIN genuine environment-string execution");
      require(v.native_acceptance_claimed===false&&v.chunk_raw_bytes===12288,"BEGIN source contract");
      const r=normalize(v.record);
      require(Number.isSafeInteger(r.bytes)&&r.bytes>0&&r.bytes<=1048576,"per-file raw bound");
      require(v.chunks===Math.ceil(r.bytes/12288),"BEGIN chunk count");
      transfers.set(v.transfer_id,{begin:v,chunks:new Map(),complete:null});continue;
    }
    require(transfers.has(v.transfer_id),"frame without genuine BEGIN");const t=transfers.get(v.transfer_id);
    require(t.complete===null,"frame after COMPLETE");
    if(kind==="CHUNK"){
      require(Number.isInteger(v.index)&&v.index>=0&&v.index<t.begin.chunks&&v.count===t.begin.chunks&&!t.chunks.has(v.index),"chunk indices/count");
      require(typeof v.base64==="string"&&v.base64.length<=16384,"chunk transport bound");
      const bytes=U.decodeCanonicalBase64(v.base64);
      const wanted=Math.min(12288,t.begin.record.bytes-v.index*12288);
      require(bytes.length===wanted,"exact chunk length");
      t.chunks.set(v.index,bytes);continue;
    }
    const header={...v};delete header.status;
    require(v.status==="COMPLETE_ORIGINAL_BYTES"&&equal(header,t.begin),"COMPLETE differs from BEGIN");
    require(t.chunks.size===t.begin.chunks,"incomplete chunk set");
    t.complete=v;
  }
  const files=[],incomplete=[];let total=0;
  for(const [id,t]of transfers){
    if(!t.complete){incomplete.push({transfer_id:id,member:t.begin.member,received_chunks:t.chunks.size,expected_chunks:t.begin.chunks});continue;}
    const raw=new Uint8Array(t.begin.record.bytes);let offset=0;
    for(let j=0;j<t.begin.chunks;j++){const b=t.chunks.get(j);require(b!==undefined,"missing indexed chunk");raw.set(b,offset);offset+=b.length;}
    require(offset===raw.length,"assembled length");const record=U.rawIdentity(raw);
    U.assertIdentity(record,normalize(t.begin.record),t.begin.member);
    const body=U.utf8Decode(raw);require(U.equalBytes(U.utf8Encode(body),raw),"binding is not exact UTF8");
    U.parseLosslessJSON(body);total+=raw.length;require(total<=2097152,"total raw bound");
    files.push({member:t.begin.member,transfer_id:id,record,body});
  }
  files.sort((a,b)=>a.transfer_id-b.transfer_id);
  if(expected.require_both===true){
    require(files.length===2&&incomplete.length===0&&reports.length===1,"both genuine originals and export report required");
    const report=reports[0].report;
    require(report&&report.schema==="p196-a0-consumer25-host-original-binding-validation-export-v1"&&report.status==="BOTH_CURRENT_BINDING_AND_HOST_INPUT_VALIDATION_ORIGINALS_EXPORTED","successful complete export report");
    require(report.source_commit===expected.source_commit&&report.run_id===String(expected.run_id)&&report.attempt===String(expected.attempt),"report current execution");
    require(report.native_raw_members_added===0&&report.native_acceptance_claimed===false&&report.original_bytes_rewritten===0&&report.missing_originals_synthesized===0&&report.provider_requests===0&&report.native_processes===0,"report unchanged native raw members and zero synthetic/provider/native operations");
    require(Array.isArray(report.missing_originals)&&report.missing_originals.length===0&&Array.isArray(report.export_errors)&&report.export_errors.length===0,"report genuine completion");
    require(Object.keys(report.files).sort().join("\\n")===members.slice().sort().join("\\n"),"report exact two member set");
    for(const file of files)U.assertIdentity(file.record,normalize(report.files[file.member]),"report member "+file.member);
  }
  return {schema:"p196-a0-consumer25-host-binding-validation-originals-decoded-v1",status:files.length===2&&incomplete.length===0?"BOTH_BINDING_AND_HOST_INPUT_VALIDATION_ORIGINALS_COMPLETE":"ONLY_GENUINELY_COMPLETE_BINDING_VALIDATION_ORIGINALS_RETURNED",source_commit:expected.source_commit,run_id:expected.run_id,attempt:expected.attempt,original_log:U.rawIdentity(logBytes),frame_count:frameCount,frame_bytes:frameBytes,raw_bytes:total,files,incomplete,reports,native_raw_members_added:0,native_acceptance:false,missing_bytes_synthesized:0};
}