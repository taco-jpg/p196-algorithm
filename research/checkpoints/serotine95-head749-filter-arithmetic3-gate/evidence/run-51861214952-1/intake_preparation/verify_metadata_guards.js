function testWidth19IntakeGuards(U,D,streamFactory,rangeFactory){
 const results=[],expect=(name,accept,fn)=>{let accepted=true,error=null;try{fn();}catch(e){accepted=false;error=String(e.message||e);}results.push({name,expected:accept?"ACCEPT":"REJECT",observed:accepted?"ACCEPT":"REJECT",passed:accepted===accept,error});};
 const clone=x=>JSON.parse(JSON.stringify(x)),SHA="13b0636dd7afab7494bcfe2a5ee90017cf44dae021c0d85ac71e3ddf39ab0c91";
 const map={schema:"p196-exact-consecutive-zip-chunks-v1",bytes:7974468,sha256:SHA,original_zip_git_blob:"a".repeat(40),chunks:Array.from({length:4},(_,i)=>({index:i,offset:i*2097152,path:"archive_parts/part-"+String(i).padStart(4,"0")+".bin",bytes:i===3?1683012:2097152,sha256:"b".repeat(64),git_blob:"c".repeat(40)}))};
 const S=streamFactory(U,D),R=rangeFactory(U,D);
 expect("stream_fixed_metadata_without_payload",true,()=>S.begin(map));
 for(const [key,value]of [["schema","p196-exact-consecutive-zip-chunks-v2"],["bytes",7974467],["sha256","0".repeat(64)],["original_zip_git_blob",null]]){
  expect("reject_stream_"+key,false,()=>{const x=clone(map);x[key]=value;S.begin(x);});
 }
 expect("reject_missing_chunk",false,()=>{const x=clone(map);x.chunks.pop();S.begin(x);});
 for(const [key,value]of [["index",1],["offset",1],["path","archive_parts/else.bin"],["bytes",2097151],["sha256","b"],["git_blob","x".repeat(40)]]){
  expect("reject_chunk_"+key,false,()=>{const x=clone(map);x.chunks[0][key]=value;S.begin(x);});
 }
 expect("reject_wrong_final_size",false,()=>{const x=clone(map);x.chunks[3].bytes=2097152;S.begin(x);});
 expect("reject_nonsequential_stream",false,()=>S.append(S.begin(map),map,1,new Uint8Array(1)));
 expect("reject_wrong_payload_size_without_real_payload",false,()=>S.append(S.begin(map),map,0,new Uint8Array(1)));
 expect("reject_finished_stream",false,()=>{const state=S.begin(map);state.finished=true;S.append(state,map,0,new Uint8Array(1));});
 expect("reject_incomplete_finalization",false,()=>S.finish(S.begin(map)));
 const e={bytes:7974468,sha256:SHA},m={member_count:1,uncompressed_bytes:1,members:{"fixture.txt":{bytes:1,compressed_bytes:1,compression:0,crc32:"00000000",sha256:"0".repeat(64),git_blob:"0".repeat(40)}}};
 expect("range_fixed_metadata_without_payload",true,()=>R.begin(e,m,["fixture.txt"]));
 expect("reject_wrong_fixed_archive",false,()=>R.begin({...e,bytes:7974467},m,["fixture.txt"]));
 expect("reject_archive_over_historical_cap",false,()=>R.begin({...e,bytes:67108865},m,["fixture.txt"]));
 expect("reject_wrong_archive_sha",false,()=>R.begin({...e,sha256:"0".repeat(64)},m,["fixture.txt"]));
 expect("reject_directory_count_mismatch",false,()=>R.begin(e,{...m,member_count:2},["fixture.txt"]));
 expect("reject_directory_over_240",false,()=>R.begin(e,{member_count:241,uncompressed_bytes:241,members:Object.fromEntries(Array.from({length:241},(_,i)=>["f"+i,m.members["fixture.txt"]]))},[]));
 expect("reject_uncompressed_total_over_bound",false,()=>R.begin(e,{...m,uncompressed_bytes:268435457},["fixture.txt"]));
 expect("reject_duplicate_selected",false,()=>R.begin(e,m,["fixture.txt","fixture.txt"]));
 expect("reject_missing_selected",false,()=>R.begin(e,m,["absent"]));
 expect("reject_selected_member_over_2MiB",false,()=>R.begin(e,{...m,members:{"fixture.txt":{...m.members["fixture.txt"],bytes:2097153}}},["fixture.txt"]));
 expect("reject_unsafe_selected_path",false,()=>R.begin(e,{member_count:1,uncompressed_bytes:1,members:{"../fixture":m.members["fixture.txt"]}},["../fixture"]));
 expect("reject_range_finished_state",false,()=>{const state=R.begin(e,m,["fixture.txt"]);state.finished=true;R.append(state,new Uint8Array(1),m);});
 expect("reject_incomplete_range",false,()=>R.finish(R.begin(e,m,["fixture.txt"])));
 return{schema:"p196-width19-intake-metadata-guard-fixtures-v1",status:results.every(x=>x.passed)?"PASS":"FAILED",checks_total:results.length,accepted:results.filter(x=>x.expected==="ACCEPT").length,rejected:results.filter(x=>x.expected==="REJECT").length,checks_failed:results.filter(x=>!x.passed).length,fixtures:results,original_payload_reads:0,original_core_validator_invocations:0,whole_storage_validator_invocations:0,native_calls:0,qualification:"Only synthetic metadata and one-byte rejection inputs were used. No genuine ZIP stream, original member, production intake core, or original storage validator was invoked."};
}

