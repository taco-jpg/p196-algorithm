function makeQ9ChunkIntake(D) {
  const ORIGINAL={"run_id":51785343977,"run_attempt":1,"job_id":160094092615,"head_sha":"b46cca6756f55d4925c26d7aa4efa9bd9419a906","conclusion":"success","artifact_id":17847833768,"artifact_bytes":15856036,"artifact_sha256":"9fd389aaaab59fd42a48fef759f9d124394da32cdc3fda71c6f30e545880cca3","metadata_checkpoint":"acf10937aef034e0b8cf85ca66a7b152632240d0"};
  const OBJECT={"module":"P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic","member":"actual-target-files/P196/Actual196NongrowthAdjacency/OuterElevenNineFifthTupleNineArithmetic.olean","bytes":24831688,"sha256":"6e28c972dbed060aa05680c27d8030adf089df8fd5a0ca9737f8227e7dd9cb47"};
  const CHUNK=2*1024*1024;
  const need=(b,c)=>{if(!b)throw Error(c);};
  const hex=(s,n)=>typeof s==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(s);
  const same=(a,b)=>a&&Object.keys(a).length===Object.keys(b).length&&Object.keys(b).every(k=>a[k]===b[k]);
  function validateMap(kind,map){
    need(kind==="zip"||kind==="object","CHUNK_STREAM_KIND");
    need(map&&same(map.original,ORIGINAL),"CHUNK_ORIGINAL_IDENTITY");
    let size,sha,git,crc=null,prefix;
    if(kind==="object"){
      need(map.schema==="p196-exact-consecutive-selected-object-chunks-v1","OBJECT_MAP_SCHEMA");
      need(same(map.selected_object,OBJECT),"SELECTED_OBJECT_IDENTITY");
      need(map.chunk_bytes===CHUNK&&map.chunk_count===12,"OBJECT_MAP_COUNTS");
      need(map.mathematical_acceptance===null,"TRANSPORT_MUST_NOT_CLAIM_ACCEPTANCE");
      const r=map.original_member;
      need(r&&r.bytes===OBJECT.bytes&&r.sha256===OBJECT.sha256,"OBJECT_MEMBER_IDENTITY");
      need(r.carrier_path==="members/"+OBJECT.member&&hex(r.git_blob,40)&&hex(r.crc32,8),"OBJECT_MEMBER_LOCATOR");
      need(map.original_member_crc32===r.crc32,"OBJECT_MEMBER_CRC_BINDING");
      size=OBJECT.bytes;sha=OBJECT.sha256;git=r.git_blob;crc=r.crc32;prefix="selected_object_parts/";
    }else{
      need(map.schema==="p196-exact-consecutive-zip-chunks-v1","ZIP_MAP_SCHEMA");
      need(map.bytes===ORIGINAL.artifact_bytes&&map.sha256===ORIGINAL.artifact_sha256,"ZIP_IDENTITY");
      need(hex(map.original_zip_git_blob,40),"ZIP_GIT_IDENTITY");
      size=map.bytes;sha=map.sha256;git=map.original_zip_git_blob;prefix="archive_parts/";
    }
    const count=Math.ceil(size/CHUNK);
    need(Array.isArray(map.chunks)&&map.chunks.length===count,"CHUNK_COUNT");
    for(let i=0;i<count;i++){
      const p=map.chunks[i],bytes=Math.min(CHUNK,size-i*CHUNK);
      need(p&&p.index===i&&p.offset===i*CHUNK&&p.bytes===bytes&&bytes>0,"CHUNK_CONTIGUITY");
      need(p.path===prefix+"part-"+String(i).padStart(4,"0")+".bin","CHUNK_PATH");
      need(hex(p.sha256,64)&&hex(p.git_blob,40),"CHUNK_DIGEST_FIELDS");
      if(kind==="object")need(hex(p.crc32,8),"OBJECT_CHUNK_CRC_FIELD");
    }
    return {kind,size,sha256:sha,git_blob:git,crc32:crc,chunks:map.chunks};
  }
  function begin(kind,map){
    const expected=validateMap(kind,map);
    return {schema:"p196-q9-bounded-integrity-state-v1",expected,next_index:0,bytes:0,
      sha256:D.create("sha256"),git:D.gitCreate(expected.size),crc32:0xffffffff,finished:false};
  }
  function append(state,bytes){
    need(state&&state.schema==="p196-q9-bounded-integrity-state-v1"&&!state.finished,"CHUNK_STATE");
    need(bytes instanceof Uint8Array&&bytes.length>0&&bytes.length<=CHUNK,"BOUNDED_CHUNK_BYTES");
    const p=state.expected.chunks[state.next_index];
    need(p&&p.offset===state.bytes&&bytes.length===p.bytes,"UNEXPECTED_OR_REORDERED_CHUNK");
    const localSha=D.create("sha256"),localGit=D.gitCreate(bytes.length);
    D.update(localSha,bytes);D.update(localGit,bytes);
    need(D.finish(localSha)===p.sha256,"CHUNK_SHA256");
    need(D.finish(localGit)===p.git_blob,"CHUNK_GIT_SHA1");
    const localCrc=D.crcFinish(D.crcUpdate(0xffffffff,bytes)).toString(16).padStart(8,"0");
    if(state.expected.kind==="object")need(localCrc===p.crc32,"CHUNK_CRC32");
    D.update(state.sha256,bytes);D.update(state.git,bytes);
    state.crc32=D.crcUpdate(state.crc32,bytes);
    state.next_index++;state.bytes+=bytes.length;
    return {index:p.index,offset:p.offset,bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob,
      crc32:localCrc,passed:true};
  }
  function finish(state){
    need(state&&!state.finished,"CHUNK_STATE_FINISHED");
    need(state.next_index===state.expected.chunks.length&&state.bytes===state.expected.size,"INCOMPLETE_CHUNK_STREAM");
    const sha256=D.finish(state.sha256),git=D.finish(state.git);
    const crc32=D.crcFinish(state.crc32).toString(16).padStart(8,"0");
    need(sha256===state.expected.sha256&&git===state.expected.git_blob,"WHOLE_STREAM_IDENTITY");
    if(state.expected.crc32!==null)need(crc32===state.expected.crc32,"WHOLE_OBJECT_CRC32");
    state.finished=true;
    return {schema:"p196-q9-original-stream-integrity-result-v1",kind:state.expected.kind,
      bytes:state.bytes,sha256,git_blob:git,crc32,chunks:state.next_index,
      maximum_part_bytes:CHUNK,original:ORIGINAL,mathematical_acceptance:null,
      source_receipts_types_axioms_and_dependencies_reviewed:false,
      original_archive_members_decompressed_by_this_helper:false};
  }
  return {validateMap,begin,append,finish};
}
