"use strict";
function makePhysical2ArchiveStream(U){
 const D=makePhysical2StreamingDigests();
 const BYTES=77848984,PART=2097152,COUNT=38,LAST=254360;
 const SHA="a492fb6968a34b740af54a99a093bb80f3e2e56665e30254a6781b13285b4a2f";
 const GIT="29caebf7f568997c276150498ee38520fa7759f2";
 const need=(ok,code)=>{if(!ok)throw Error(code);};
 function begin(expected){
  need(expected.bytes===BYTES&&expected.sha256===SHA&&expected.computed_git_blob===GIT,"FIXED_PHYSICAL2_STREAM_CASE");
  const git=D.create("sha1");
  D.update(git,U.utf8encode("blob 77848984\0"));
  return {schema:"p196-fixed-physical2-archive-stream-v1",bytes:0,next_index:0,receipts:[],sha_state:D.create("sha256"),git_state:git,finished:false};
 }
 function append(state,part,pin){
  need(!state.finished&&state.next_index<COUNT,"PHYSICAL2_STREAM_STATE");
  const i=state.next_index,length=i===COUNT-1?LAST:PART;
  need(part instanceof Uint8Array&&part.length===length,"PHYSICAL2_FIXED_PART_SIZE");
  need(pin.index===i&&pin.offset===i*PART&&pin.bytes===length,"PHYSICAL2_FIXED_PART_POSITION");
  const partSHA=D.create("sha256"),partGit=D.gitCreate(part.length);
  D.update(partSHA,part);D.update(partGit,part);
  const sha256=D.finish(partSHA),git_blob=D.finish(partGit);
  need(sha256===pin.sha256&&git_blob===pin.git_blob,"PHYSICAL2_ORIGINAL_CHUNK_IDENTITY");
  D.update(state.sha_state,part);D.update(state.git_state,part);
  state.bytes+=part.length;state.next_index++;
  need(state.bytes<=BYTES,"PHYSICAL2_STREAM_OVERREAD");
  const receipt={index:i,offset:state.bytes,bytes:part.length,sha256,git_blob};
  state.receipts.push(receipt);return receipt;
 }
 function finish(state){
  need(!state.finished&&state.bytes===BYTES&&state.next_index===COUNT&&state.receipts.length===COUNT,"PHYSICAL2_COMPLETE_STREAM");
  const actual={bytes:state.bytes,sha256:D.finish(state.sha_state),git_blob:D.finish(state.git_state)};
  need(actual.sha256===SHA&&actual.git_blob===GIT,"PHYSICAL2_WHOLE_ORIGINAL_IDENTITY");
  state.finished=true;return actual;
 }
 return {begin,append,finish};
}
