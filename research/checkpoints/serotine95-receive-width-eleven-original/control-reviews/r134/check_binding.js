function checkWidthElevenReceiverBinding(I,B,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),test=(name,f)=>{try{rows.push({name,pass:!!f()});}catch(e){rows.push({name,pass:false,error:String(e)});}},pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]),J=x=>JSON.stringify(x,null,2)+"\n",read=k=>JSON.parse(B.ordinary_files[k].body);
 const c=read("bound_contract"),r=read("bound_readiness"),d=read("binding_delta"),a=read("author_receipt"),root=read("root_report");
 test("actual source core retained",()=>B.source_commit===I.source_commit&&I.core_metadata.sha===I.source_commit&&I.core_metadata.parents.length===1&&I.core_metadata.parents[0].sha==="c5ca3f07fbd75efca60af23682d8953d797fdcba");
 test("actual bound sole source parent",()=>B.bound_meta.parents.length===1&&B.bound_meta.parents[0].sha===I.source_commit);
 test("actual author final sole bound parent",()=>B.author_final_meta.parents.length===1&&B.author_final_meta.parents[0].sha===B.bound_meta.sha);
 for(const [name,f] of Object.entries(B.ordinary_files))test("whole current ordinary body "+name,()=>pin(f.body,f.pin));
 test("two and only two documentary frames",()=>d.source_core.commit===I.source_commit&&d.file_frames.length===2&&eq(d.file_frames.map(x=>x.path).sort(),["READINESS.json","REVIEW_CONTRACT.json"]));
 for(const f of d.file_frames)test("exact forward inverse "+f.path,()=>{
  const old=I.current[f.path],now=B.ordinary_files[f.path==="READINESS.json"?"bound_readiness":"bound_contract"].body,x=JSON.parse(old),y=JSON.parse(now);
  const before=x[f.key],after=y[f.key];x[f.key]=f.after_value;y[f.key]=f.before_value;
  return before===null&&after===I.source_commit&&f.before_value===null&&f.after_value===I.source_commit&&pin(old,f.before_pin)&&pin(now,f.after_pin)&&J(x)===now&&J(y)===old;
 });
 test("actual13 documentary paths and two modifications",()=>B.actual_binding_delta.length===13&&B.actual_binding_delta.filter(x=>x.status==="MODIFY").length===2&&B.actual_binding_delta.filter(x=>x.status==="ADD").length===11&&B.actual_binding_delta.every(x=>x.path.startsWith(B.prefix+"/")));
 test("only two current core files modified",()=>eq(B.actual_binding_delta.filter(x=>x.status==="MODIFY").map(x=>x.path.slice(B.prefix.length+1)).sort(),["READINESS.json","REVIEW_CONTRACT.json"]));
 test("every authored documentary leaf matches actual delta",()=>a.documentary_files.length===13&&a.documentary_files.every(f=>{const x=B.actual_binding_delta.find(x=>x.path===B.prefix+"/"+f.path);return x&&x.after.mode==="100644"&&x.after.type==="blob"&&x.after.sha===f.git_blob&&x.after.size===f.bytes&&f.commit===B.bound_meta.sha;}));
 test("all18 executable input and other core files unchanged",()=>d.unchanged_core_paths.length===18&&d.unchanged_core_paths.every(p=>!B.actual_binding_delta.some(x=>x.path===B.prefix+"/"+p))&&d.unchanged_core_paths.every(p=>Object.hasOwn(I.current,p)));
 test("author receipt only final delta and exact pin",()=>B.actual_author_final_delta.length===1&&B.actual_author_final_delta[0].status==="ADD"&&B.actual_author_final_delta[0].path===B.prefix+"/binding/RETURNED_AUTHOR_RECEIPT.json"&&B.actual_author_final_delta[0].after.sha===B.ordinary_files.author_receipt.pin.git_blob);
 test("whole author receipt actual identities",()=>a.source_core.commit===I.source_commit&&a.source_core.tree===I.core_metadata.tree.sha&&a.documentary_binding.commit===B.bound_meta.sha&&a.documentary_binding.tree===B.bound_meta.tree.sha);
 test("author331 and binding49 separately attributed",()=>a.returned_exported_checks.author.passed===331&&a.returned_exported_checks.author.failed===0&&a.returned_exported_checks.documentary_binding.passed===49&&a.returned_exported_checks.documentary_binding.failed===0&&a.complete_inputs.references===33&&!a.complete_inputs.contains_original_terminal_or_log_bodies&&!a.complete_inputs.contains_opaque_object_or_archive_bodies);
 test("current contract actual source and exact four pins",()=>c.reviewed_source_commit===I.source_commit&&pin(I.current["receive_originals.py"],c.receiver_pin)&&pin(I.current["validate_originals.py"],c.validator_pin)&&pin(I.current["workflow_candidate.yml.txt"],c.workflow_pin)&&pin(I.current["RECEIVE_PLAN.json"],c.prepared_plan_pin));
 test("current readiness remains unarmed no carrier",()=>r.source_commit===I.source_commit&&r.payload_latch==="UNREQUESTED0"&&r.workflow_active===false&&r.actual_carrier_commit===null&&r.actual_descriptor_commit===null&&r.native_processes===0&&r.accepted_proof_replays===0);
 test("Root report actual sole source-core parent",()=>B.root_report_meta.parents.length===1&&B.root_report_meta.parents[0].sha===I.source_commit);
 test("Root final actual sole report parent",()=>B.root_final_meta.parents.length===1&&B.root_final_meta.parents[0].sha===B.root_report_meta.sha);
 test("Root final receipt-only addition",()=>B.actual_root_final_delta.length===1&&B.actual_root_final_delta[0].status==="ADD"&&B.actual_root_final_delta[0].after.sha===B.ordinary_files.root_receipt.pin.git_blob);
 test("Root current control full identity and four hashes",()=>root.schema===c.report_schema&&root.status==="PASS"&&root.source_commit===I.source_commit&&root.checks_passed===147&&root.checks_failed===0&&root.receiver_sha256===c.receiver_pin.sha256&&root.validator_sha256===c.validator_pin.sha256&&root.workflow_sha256===c.workflow_pin.sha256&&root.prepared_plan_sha256===c.prepared_plan_pin.sha256);
 test("distinct current non-author reviewer identities",()=>root.reviewer!==c.author&&root.reviewer!=="R134 /root/verification_access"&&c.author==="native117_retry /root/native117_retry"&&c.two_distinct_non_author_reviewers_required===true);
 test("actual sibling documentary lines explicitly qualified",()=>B.root_report_meta.parents[0].sha===B.bound_meta.parents[0].sha&&B.root_final_meta.sha!==B.author_final_meta.sha&&B.lineage_qualification.includes("separate actual sole-parent lines"));
 test("reviewer excluded operations remain zero",()=>Object.values(B.operations).every(x=>x===0));
 return{schema:"p196-r134-width-eleven-receiver-binding-checks-v1",checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,checks:rows};
}
