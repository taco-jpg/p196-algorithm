"use strict";
function makeWidth19ArchiveStream(U,D){
 const BYTES=7974468,SHA="13b0636dd7afab7494bcfe2a5ee90017cf44dae021c0d85ac71e3ddf39ab0c91",PART=2097152,COUNT=4;
 const need=(ok,code)=>{if(!ok)throw Error(code);},hex=(x,n)=>typeof x==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(x);
 function begin(map){
  need(map&&map.schema==="p196-exact-consecutive-zip-chunks-v1"&&map.bytes===BYTES&&map.sha256===SHA&&hex(map.original_zip_git_blob,40),"WIDTH19_FIXED_CHUNK_MAP");
  need(Array.isArray(map.chunks)&&map.chunks.length===COUNT,"WIDTH19_FIXED_CHUNK_COUNT");
  for(let i=0;i<COUNT;i++){const p=map.chunks[i];need(p.index===i&&p.offset===i*PART&&p.path==="archive_parts/part-"+String(i).padStart(4,"0")+".bin"&&p.bytes===(i===3?1683012:PART)&&hex(p.sha256,64)&&hex(p.git_blob,40),"WIDTH19_EXACT_CHUNK_"+i);}
  return{schema:"p196-width19-original-archive-stream-v1",bytes:0,next_index:0,receipts:[],sha256_state:D.create("sha256"),git_state:D.gitCreate(BYTES),expected_git_blob:map.original_zip_git_blob,finished:false};
 }
 function append(state,map,index,bytes){
  need(!state.finished&&index===state.next_index&&index>=0&&index<COUNT,"WIDTH19_STREAM_ORDER");
  const p=map.chunks[index];need(bytes instanceof Uint8Array&&bytes.length===p.bytes&&bytes.length<=PART,"WIDTH19_PART_SIZE");
  const chunkSha=U.sha256(bytes),g=D.gitCreate(bytes.length);D.update(g,bytes);const chunkGit=D.finish(g);
  need(chunkSha===p.sha256&&chunkGit===p.git_blob,"WIDTH19_PART_DIGEST");
  D.update(state.sha256_state,bytes);D.update(state.git_state,bytes);state.bytes+=bytes.length;state.next_index++;
  need(state.bytes<=BYTES,"WIDTH19_ARCHIVE_BOUND");
  const receipt={index,offset:state.bytes,bytes:bytes.length,sha256:chunkSha,git_blob:chunkGit};state.receipts.push(receipt);return receipt;
 }
 function finish(state){
  need(!state.finished&&state.next_index===COUNT&&state.bytes===BYTES&&state.receipts.length===COUNT,"WIDTH19_COMPLETE_STREAM");
  const result={bytes:state.bytes,sha256:D.finish(state.sha256_state),git_blob:D.finish(state.git_state)};
  need(result.sha256===SHA&&result.git_blob===state.expected_git_blob,"WIDTH19_WHOLE_ARCHIVE_DIGEST");state.finished=true;state.result=result;return result;
 }
 return{begin,append,finish};
}
