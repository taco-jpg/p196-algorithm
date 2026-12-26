async function inflateNextBound385cMember(tools,load,store){
 const U=Function(load("std_utils").content+";return makeEvidenceUtilities();")();
 const D=Function(load("std_digests").content+";return makeStreamingDigests();")();
 const R=Function(load("bound_intake_range_adaptation").text+";return makeBoundedBound385cZipReader;")()(U,D);
 const Pako=Function("var module={exports:{}},exports=module.exports;"+load("physical2_pako").content+";return module.exports;")();
 const Encoder=Function(load("bound_actual_checkpoint_encoding_source")+";return makeBound385cCheckpointEncoding;")()(U);
 const paths=load("bound_intake_expected").required_members,completed=load("bound_actual_inflations")||[],members=load("bound_actual_members")||{},i=completed.length,path=paths[i];
 if(i>=48||members[path]||load("bound_actual_pending_inflation"))throw Error("INVALID_ONCE_ONLY_INFLATION");
 const ledger=load("bound_actual_ledger");
 ledger.selected_original_inflations.push({index:i,path,status:"INVOKING_ONCE"});store("bound_actual_ledger",ledger);
 const raw=R.inflateSelected(load("bound_actual_range"),path,Pako);
 const record={path,bytes:raw.bytes,sha256:raw.sha256,git_blob:raw.git_blob,crc32:raw.crc32};
 const binary=path.endsWith(".olean"),payload=binary?Encoder.encode(raw.bytes_data):U.utf8decode(raw.bytes_data);
 const capture={schema:"p196-selected-original-member-capture-v1",index:i,carrier:load("bound_intake_actual_carrier").commit,original_member:path,...record,encoding:binary?"base64":"utf-8",content:payload,extraction_invocation:1};
 store("bound_actual_pending_inflation",capture);
 if(!binary){record.content=payload;if(path.endsWith(".json"))record.data=JSON.parse(payload);}
 members[path]=record;store("bound_actual_members",members);
 const captureText=JSON.stringify(capture)+"\n",capturePath=load("bound_actual_prefix")+"/selected_members/"+String(i).padStart(2,"0")+".json";
 const saved=await tools.mcp__codex_apps__github_create_file({repository_full_name:"taco-jpg/p196-algorithm",branch:load("bound_actual_branch"),path:capturePath,content:captureText,message:"Preserve original selected Bound385c member "+i+" after its sole inflation"});
 if(saved.isError||!saved.structuredContent?.commit_sha)throw Error("SELECTED_CAPTURE_WRITE_FAILED "+JSON.stringify(saved));
 const bytes=U.utf8encode(captureText),git=D.gitCreate(bytes.length);D.update(git,bytes);
 const binding={commit:saved.structuredContent.commit_sha,path:capturePath,bytes:bytes.length,sha256:U.sha256(bytes),git_blob:D.finish(git)};
 const memberPin={path,bytes:record.bytes,sha256:record.sha256,git_blob:record.git_blob,crc32:record.crc32};
 completed.push(memberPin);store("bound_actual_inflations",completed);
 const captures=load("bound_actual_member_captures")||[];captures.push({index:i,member:memberPin,capture:binding});store("bound_actual_member_captures",captures);
 ledger.selected_original_inflations[i]={index:i,path,status:"VERIFIED_AND_PRESERVED",capture:binding};store("bound_actual_ledger",ledger);
 store("bound_actual_pending_inflation",null);store("bound_actual_head",saved.structuredContent.commit_sha);
 return {index:i,path,bytes:record.bytes,sha256:record.sha256,capture_commit:saved.structuredContent.commit_sha};
}
