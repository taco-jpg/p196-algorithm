async function runFixedSavedSixIntake(input,components,fetchPart,observe) {
 const U=new Function(components["evidence_utilities.js"]+";return makeEvidenceUtilities;")()();
 const module={exports:{}},Pako=new Function("module","exports",components["pako_inflate.min.js"]+";return module.exports;")(module,module.exports);
 const code=["streaming_digests.js","six_width_upper_archive_stream.js","bounded_zip_six_width_upper.js","review_six_width_upper_chunk_storage.js","review_six_width_upper_original.js","six_width_upper_intake_reader.js"].map(n=>components[n]).join("\n");
 const makeReader=new Function(code+";return makeSixWidthUpperIntakeReader;")(),reader=makeReader(U,Pako),state=reader.begin(input);
 const ledger={schema:"p196-carrier-chunk-acquisition-ledger-v1",completed_indices:[],actual_get_min:0,actual_get_max:0,original_artifact_endpoint_requests:0,original_job_log_endpoint_requests:0,read_method:"exact saved Git blob JSON endpoints; no original artifact endpoint",requests:[]};
 observe({phase:"RECEIVING",reader_begins:1,core_invocations:0,ledger});
 try {
  for(const part of state.input.chunks.chunks){
   ledger.actual_get_min++;ledger.actual_get_max++;
   ledger.requests.push({index:part.index,git_blob:part.git_blob,status:"IN_FLIGHT"});
   observe({phase:"SAVED_PART_REQUEST_IN_FLIGHT",reader_begins:1,core_invocations:0,ledger});
   const reply=await fetchPart(part);
   if(reply.sha!==part.git_blob||reply.encoding!=="base64"||reply.size!==part.bytes||typeof reply.content!=="string")throw Error("SAVED_PART_ENVELOPE_IDENTITY");
   if(reply.content.length>4*Math.ceil(part.bytes/3)+Math.ceil(part.bytes/45)+16)throw Error("SAVED_PART_RESPONSE_BOUND");
   const bytes=U.b64decode(reply.content);
   const receipt=reader.append(state,part.index,bytes);
   ledger.completed_indices.push(part.index);
   ledger.requests.at(-1).status="COMPLETE_EXACT";
   ledger.requests.at(-1).receipt=receipt.chunk;
   observe({phase:"SAVED_PART_COMPLETE",reader_begins:1,core_invocations:0,ledger});
  }
  observe({phase:"FINISH_AND_INFLATE_IN_FLIGHT",reader_begins:1,core_invocations:0,ledger});
  const archive=reader.finish(state);
  observe({phase:"CORE_IN_FLIGHT_UNKNOWN_NO_RETRY",reader_begins:1,core_invocations:1,ledger,archive});
  const review=reader.verify(state,ledger);
  const outcome={schema:"p196-fixed-saved-six-production-outcome-v1",status:review.checks_failed===0?"VERIFIED":"FAILED",reader_phase:state.phase,reader_begins:1,core_invocations:state.core_invocations,ledger,archive,review,selected_inflations:state.input.inflations,original_requests:0,new_native_calls:0,P196_status:"UNDECIDED"};
  observe({phase:"CLOSED",status:outcome.status,reader_begins:1,core_invocations:state.core_invocations,ledger,archive});
  return outcome;
 } catch(error) {
  const failure={schema:"p196-fixed-saved-six-production-failure-v1",status:"FAILED_KNOWN",reader_phase:state.phase,reader_begins:1,core_invocations:state.core_invocations,error:String(error),ledger,original_requests:0,new_native_calls:0,restoration_ready:false};
  observe({phase:"CLOSED_FAILED",...failure});return failure;
 }
}
