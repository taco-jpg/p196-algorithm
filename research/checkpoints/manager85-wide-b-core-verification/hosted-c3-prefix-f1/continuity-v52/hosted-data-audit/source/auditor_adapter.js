function invokeExactOriginalDataAuditor(preparationRaw,metadataRaw,framesRaw,H,expected){
 const same=(raw,pin,max)=>{if(typeof raw!=="string"||H.utf8(raw).length!==pin.bytes||pin.bytes>max||H.sha256(raw)!==pin.sha256)throw Error("Exact complete original DATA invocation input changed");};
 same(preparationRaw,expected.preparation,20*1024*1024);same(metadataRaw,expected.metadata,4*1024*1024);same(framesRaw,expected.frames,192*1024*1024);
 const preparation=JSON.parse(preparationRaw),actual=JSON.parse(metadataRaw),frames=JSON.parse(framesRaw);
 if(!actual.frame_input||actual.frame_input.bytes!==expected.frames.bytes||actual.frame_input.sha256!==expected.frames.sha256||actual.frame_input.frame_count!==frames.length||!Array.isArray(actual.frames)||actual.frames.length!==0)throw Error("Complete separate original frame input required");
 actual.frames=frames;
 const entries=preparation.files.filter(x=>x.path==="audit/reproduce.js");
 if(entries.length!==1||entries[0].encoding!=="utf-8"||H.utf8(entries[0].body).length!==entries[0].bytes||H.sha256(entries[0].body)!==entries[0].sha256)throw Error("Exact reviewed entry source required");
 const started=Date.now();
 const result=new Function("preparation","actual","return ("+entries[0].body+")(preparation,actual);")(preparation,actual);
 const finished=Date.now();
 result.actual_execution_inputs={preparation:expected.preparation,actual_metadata:expected.metadata,complete_frames:expected.frames};
 result.actual_execution_boundary={runtime:"Hosted bounded Node VM pure JavaScript DATA child",execution_adapter:"Exact raw-input hashes and unchanged reviewed pure-JS entry in a credential-free Node VM child. Finite CPU, RSS, wall, and output bounds are enforced by the separate hosted supervisor.",auditor_started_unix_ms:started,auditor_finished_unix_ms:finished,auditor_elapsed_ms:finished-started,provider_calls:0,native_calls:0,archive_acquisitions:0,accepted_old_object_or_runtime_file_reads:0,original_frame_body_reserializations:0};
 return result;
}