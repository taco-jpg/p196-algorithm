"use strict";
function makeNineFourteenIntakeReader(U,Pako){
 const streamReader=makeNineFourteenArchiveStream(U),zipReader=makeBoundedNineFourteenZipReader(U,makeStreamingDigests());
 const need=(p,c)=>{if(!p)throw Error(c);};
 function begin(input){
  need(input&&input.carrier&&input.carrier.commit==="a6ba29137887546c808cbf3a32438a953c84978c","FIXED_CARRIER_REQUIRED");
  const I={...input,carrierZipGit:null};
  I.expected=JSON.parse(I.expectedFile.content);I.originalAcceptance=JSON.parse(I.originalEvidenceFile.content);
  I.chunks=JSON.parse(I.chunkMapFile.content);I.fileManifest=JSON.parse(I.fileManifestFile.content);
  I.transportReceipt=JSON.parse(I.transportReceiptFile.content);I.map=JSON.parse(I.originalMemberMapFile.content);
  I.apiArtifact=JSON.parse(I.transportApiFiles["original-artifact.json"].content);
  I.apiJob=JSON.parse(I.transportApiFiles["original-job.json"].content);
  need(I.map.member_count===171&&I.expected.required_members.length===27,"FIXED_MEMBER_COUNTS");
  const expected={bytes:7573863,sha256:"3919a3a20c115771e6b27985f80515acaa60ed14659decd81e3f8f5e563c7b58",computed_git_blob:I.chunks.computed_original_zip_git_blob};
  I.stream=streamReader.begin(expected);I.range=zipReader.begin(expected,I.map,I.expected.required_members);
  return {schema:"p196-nine-fourteen-intake-state-v1",phase:"receiving",input:I,core_invocations:0};
 }
 function append(state,index,part){
  need(state.phase==="receiving"&&index===state.input.stream.next_index,"ORDERED_FOUR_CHUNKS_ONLY");
  const I=state.input,receipt=streamReader.append(I.stream,part,I.chunks.chunks[index]);
  const ranges=zipReader.append(I.range,part,I.map);
  return {chunk:receipt,ranges};
 }
 function finish(state){
  need(state.phase==="receiving"&&state.input.stream.next_index===4,"FOUR_CHUNKS_REQUIRED");
  const I=state.input,whole=streamReader.finish(I.stream);I.index=zipReader.finish(I.range);
  I.zip={...whole,uncompressed_bytes:I.index.uncompressed_bytes};I.members={};I.inflations=[];
  for(const path of I.expected.required_members){
   const member=zipReader.inflateSelected(I.range,path,Pako);I.members[path]=member;
   I.inflations.push(Object.fromEntries(["path","bytes","sha256","git_blob","crc32"].map(k=>[k,member[k]])));
  }
  state.phase="ready";
  return {archive:I.zip,directory_members:I.index.count,selected_members:I.inflations.length};
 }
 function verify(state,chunkReadLedger){
  need(state.phase==="ready"&&state.core_invocations===0,"SINGLE_CORE_INVOCATION");
  state.core_invocations=1;state.phase="verifying";
  const I=state.input;I.chunkReadLedger=chunkReadLedger;
  I.invocation={schema:"p196-nine-fourteen-intake-invocation-v1",core_invocation:1,original_artifact_endpoint_requests:0,original_job_log_endpoint_requests:0,proof_native_commands:0};
  try{
   const result=reviewNineFourteenOriginal(I,U);state.result=result;
   state.phase=result.checks_failed===0?"verified":"failed";return result;
  }catch(error){state.phase="failed_exception";state.exception=String(error);throw error;}
 }
 return {begin,append,finish,verify};
}
