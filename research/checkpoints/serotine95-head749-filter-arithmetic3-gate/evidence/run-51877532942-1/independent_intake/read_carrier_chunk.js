async function readNextSevenAncestorCarrierChunk(index,tools,load,store){
 const D=new Function("return ("+load("Dsrc")+")")();
 const U=new Function(load("bound_evidence_utilities.js").content+"\nreturn makeEvidenceUtilities;")()();
 const GFactory=new Function(load("bound_streaming_digests.js").content+"\nreturn makeStreamingDigests;")();
 const AS=new Function(load("bound_streaming_digests.js").content+"\n"+load("seven_archive_stream")+"\nreturn makeSevenAncestorArchiveStream;")()(U);
 const ZR=new Function(load("seven_zip_reader")+"\nreturn makeBoundedSevenAncestorZipReader;")()(U,GFactory());
 const az=load("seven_intake_authorization"),K=load("seven_actual_chunk_map"),M=load("seven_actual_member_map"),S=load("seven_intake_stream_state"),R=load("seven_intake_range_state"),L=load("seven_intake_chunk_ledger"),p=K.chunks[index];
 if(S.next_index!==index||R.offset!==p.offset||L.completed_indices.length!==index||L.requests.some(x=>x.index===index))throw Error("UNEXPECTED_CHUNK_READ_OR_RESUME_STATE");
 const request={index,commit:az.carrier_commit,path:az.carrier_prefix+"/"+p.path,tool:"github.fetch_file",encoding:"base64",status:"DISPATCH_INTENDED"};
 L.requests.push(request);L.actual_get_max++;store("seven_intake_chunk_ledger",L);
 let f;
 try{f=D(await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",ref:az.carrier_commit,path:request.path,encoding:"base64"}));}
 catch(error){request.status="TOOL_OUTCOME_UNCERTAIN";request.error=String(error);store("seven_intake_chunk_ledger",L);throw error;}
 request.status="TOOL_RETURNED";L.actual_get_min++;store("seven_intake_chunk_ledger",L);
 if(f.encoding!=="base64"||typeof f.content!=="string"||f.sha!==p.git_blob)throw Error("CARRIER_CHUNK_API_IDENTITY");
 const raw=U.b64decode(f.content.replace(/\s/g,""));
 const receipt=AS.append(S,raw,p);store("seven_intake_stream_state",S);
 const rangeReceipt=ZR.append(R,raw,M);store("seven_intake_range_state",R);
 request.status="COMPLETE_BYTES_AUTHENTICATED_AND_STATE_SAVED";request.api_git_blob=f.sha;request.bytes=raw.length;request.sha256=receipt.sha256;request.git_blob=receipt.git_blob;
 L.completed_indices.push(index);store("seven_intake_chunk_ledger",L);
 return {chunk:receipt,zip_range:rangeReceipt,completed_indices:L.completed_indices,actual_get_min:L.actual_get_min,actual_get_max:L.actual_get_max};
}
