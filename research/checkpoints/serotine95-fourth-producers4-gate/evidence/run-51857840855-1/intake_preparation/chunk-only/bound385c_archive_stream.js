"use strict";
function makeBound385cArchiveStream(U){
 const D=makeStreamingDigests();
 const BYTES=54774022,PART=2097152,COUNT=27,LAST=248070;
 const SHA="46ad41f8cec4df4c6240c5627ebb11a7c54eecde393f5238325087662c83ec08";
 const gitId=x=>typeof x==="string"&&/^[0-9a-f]{40}$/.test(x);
 const need=(ok,code)=>{if(!ok)throw Error(code);};
 function begin(expected){
  need(expected.bytes===BYTES&&expected.sha256===SHA&&gitId(expected.computed_git_blob),"FIXED_BOUND385C_STREAM_CASE");
  const git=D.create("sha1");
  D.update(git,U.utf8encode("blob 54774022\0"));
  return {schema:"p196-fixed-bound385c-archive-stream-v1",expected_git_blob:expected.computed_git_blob,bytes:0,next_index:0,receipts:[],sha_state:D.create("sha256"),git_state:git,finished:false};
 }
 function append(state,part,pin){
  need(!state.finished&&state.next_index<COUNT,"BOUND385C_STREAM_STATE");
  const i=state.next_index,length=i===COUNT-1?LAST:PART;
  need(part instanceof Uint8Array&&part.length===length,"BOUND385C_FIXED_PART_SIZE");
  need(pin.index===i&&pin.offset===i*PART&&pin.bytes===length,"BOUND385C_FIXED_PART_POSITION");
  const partSHA=D.create("sha256"),partGit=D.gitCreate(part.length);
  D.update(partSHA,part);D.update(partGit,part);
  const sha256=D.finish(partSHA),git_blob=D.finish(partGit);
  need(sha256===pin.sha256&&git_blob===pin.git_blob,"BOUND385C_ORIGINAL_CHUNK_IDENTITY");
  D.update(state.sha_state,part);D.update(state.git_state,part);
  state.bytes+=part.length;state.next_index++;
  need(state.bytes<=BYTES,"BOUND385C_STREAM_OVERREAD");
  const receipt={index:i,offset:state.bytes,bytes:part.length,sha256,git_blob};
  state.receipts.push(receipt);return receipt;
 }
 function finish(state){
  need(!state.finished&&state.bytes===BYTES&&state.next_index===COUNT&&state.receipts.length===COUNT,"BOUND385C_COMPLETE_STREAM");
  const actual={bytes:state.bytes,sha256:D.finish(state.sha_state),git_blob:D.finish(state.git_state)};
  need(actual.sha256===SHA&&actual.git_blob===state.expected_git_blob,"BOUND385C_WHOLE_ORIGINAL_IDENTITY");
  state.finished=true;return actual;
 }
 return {begin,append,finish};
}
