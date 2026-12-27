function checkPacket(index,files,handoff,repair,H){
 const ck=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const add=(id,pass)=>ck.push({id,pass:!!pass});
 add("thirteen_paths",index.files.length===13&&new Set(index.files.map(x=>x.path)).size===13);
 for(const r of index.files)add("full_author_path."+r.path,eq(H.pin(files[r.path].text),pin(r)));
 add("author_byte_total",index.bytes===index.files.reduce((n,r)=>n+r.bytes,0));
 add("handoff_restoration",eq(handoff.restoration,H.pin(files["RESTORATION.json"].text)));
 add("handoff_inverse",eq(handoff.whole_inverse,H.pin(files["WHOLE_METADATA_INVERSE.json"].text)));
 add("handoff_inventory",eq(handoff.source_inventory,H.pin(files["SOURCE_INVENTORY.json"].text)));
 add("handoff_contract",eq(handoff.consumer_contract,H.pin(files["CONSUMER_CONTRACT.json"].text)));
 const old=files["history/FAILED_BUILDER_SOURCE.js.txt"].text,current=files["BUILDER_SOURCE.js.txt"].text;
 add("old_builder_pin",eq(H.pin(old),repair.prior));add("current_builder_pin",eq(H.pin(current),repair.current));
 add("one_old_region",old.split(repair.region.old).length===2);add("one_new_region",current.split(repair.region.new).length===2);
 add("whole_builder_forward",old.replace(repair.region.old,repair.region.new)===current);
 add("whole_builder_inverse",current.replace(repair.region.new,repair.region.old)===old);
 const failure=files["history/METADATA_PREPARATION_FAILURE.json"].value,exec=files["AUTHOR_EXECUTION.json"].value;
 add("failed_utility_preserved",failure.source_or_native_calls===0&&eq(failure.builder,repair.prior));
 add("two_metadata_attempts",exec.metadata_utility_calls===2&&exec.current_attempt.status==="PASS"&&exec.native_or_subject_invocations===0&&exec.payload_reads===0);
 add("failure_bound",eq(exec.original_attempt.failure,H.pin(files["history/METADATA_PREPARATION_FAILURE.json"].text)));
 return {schema:"p196-independent-native47-author-packet-comparison-v1",checks:ck,all_pass:ck.every(x=>x.pass),count:ck.length,whole_builder_inverse:{before:old,after:current,repair},actions:{builder_invocations:0,subject_invocations:0,payload_reads:0}};
}
