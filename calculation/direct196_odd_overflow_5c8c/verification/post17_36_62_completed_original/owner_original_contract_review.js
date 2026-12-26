function reviewCompletedOriginal(load){
const H=eval("("+load("sha256_fn")+")"),U=eval("("+load("utf8_len_fn")+")"),sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x,S=x=>JSON.stringify(sort(x));
const texts=load("post17_completed_export_texts"),records=load("post17_completed_original_records"),frames=load("post17_completed_export_frames"),binary=load("post17_completed_binary_records"),p=load("post17_completed_parsed"),whole=records["execution.json"],policy=load("post17_resume33_policy"),oldWhole=load("post17_gate16_original_execution"),oldTexts=load("post17_gate16_export_texts"),original=load("post17_completed_original"),checks=[];
const ok=(id,pass)=>{checks.push({id,pass});if(!pass)throw Error(id);};
for(const f of frames)ok("exact original frame "+f.meta.member,H(f.text)===f.meta.sha256&&U(f.text)===f.meta.bytes);
ok("raw policy original selected bytes",texts["policy.json"]===load("post17_resume33_policy_text"));
ok("whole original record and original stdout",S(whole)===S(p.whole)&&H(texts["execution.json"])===load("post17_completed_execution_expected_sha256"));
ok("all36 originals and62 assertions",whole.status==="ISOLATED_ACCEPTANCE"&&whole.completed_targets.length===36&&whole.endpoint_count===62&&Object.keys(whole.targets).length===36&&whole.completed_full_type_audits.length===36);
ok("original intake exact stdout",S(records["intake.json"])===S(p.intake));
ok("original33 stage exact stdout",S(records["complete_resume/receipt.json"])===S(p.stage));
ok("exact accepted314 bytes reused",texts["accepted_inputs.json"]===oldTexts["accepted_inputs.json"]&&Object.keys(records["accepted_inputs.json"]).length===314);
ok("exact parsed350 import map reused",texts["parsed_imports.json"]===oldTexts["parsed_imports.json"]);
ok("original history pins unchanged",texts["original_pins.json"]===oldTexts["original_pins.json"]);
ok("original input-origin receipt unchanged",texts["accepted_input_origin_receipt.json"]===oldTexts["accepted_input_origin_receipt.json"]);
ok("same pinned compiler and checker",records["runtime.json"].compiler_sha256===policy.runtime.compiler_sha256&&records["runtime.json"].checker_sha256===policy.runtime.checker_sha256&&records["runtime.json"].status==="passed");
ok("original checker bootstrap stdout",S(records["runtime.json"].checker_bootstrap)===S(p.bootstrap));
const contracts=[],parseAxioms=t=>Object.fromEntries([...t.matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g)].map(x=>[x[1],x[2].split(",").map(y=>y.trim()).filter(Boolean)]));
for(const m of policy.target_order.slice(0,33)){
 const prev=JSON.parse(JSON.stringify(oldWhole.targets[m]));prev.receipt="complete_resume/original/"+prev.receipt;prev.native_verification="original_four_actions_reused";prev.original_run=oldWhole.targets[m].original_run??load("post17_resume33_cfg").original.run_id;
 ok("prior original contract preserved "+m,S(whole.targets[m])===S(prev));
 ok("staged original source object audit "+m,p.stage.bindings[m].source_sha256===whole.targets[m].source_sha256&&p.stage.bindings[m].object_sha256===whole.targets[m].object_sha256);
}
for(let i=33;i<36;i++){
 const m=policy.target_order[i],d=policy.targets[m],name=m.split(".").pop(),root="targets/"+String(i).padStart(2,"0")+"_"+name+"/",local=records[root+"execution.json"],target=records[root+"target-0.json"],wr=whole.targets[m],native=p.completed.find(x=>x.module===m),srcMember="payload/"+d.source,objMember="payload/"+d.object,auditMember="audits/"+name+".lean",obj=binary.find(x=>x.member==="post17-36-isolated/"+objMember);
 ok("new local complete "+m,local.status==="ISOLATED_ACCEPTANCE"&&S(local.completed_targets)===S([m])&&Object.keys(local.targets).length===1);
 ok("new target raw local equality "+m,S(local.targets[m])===S(target));
 ok("new target complete fields "+m,target.status==="passed"&&target.stage==="complete"&&target.module===m&&target.source_unchanged===true&&target.object_unchanged===true&&target.object_unchanged_after_replay===true&&target.strict_object_and_replayed_object_identical===true);
 ok("new original source selected "+m,target.source_sha256===d.source_sha256&&H(texts[srcMember])===d.source_sha256&&texts[srcMember]===load("post17_completed_selected_text:"+m+":source")&&target.source.endsWith("/"+d.source));
 ok("new original full audit selected "+m,H(texts[auditMember])===d.audit_sha256&&texts[auditMember]===load("post17_completed_selected_text:"+m+":audit")&&wr.full_type_audit_sha256===d.audit_sha256);
 ok("new original object binding "+m,obj&&obj.bytes>0&&obj.bytes<=16777216&&obj.sha256===target.object_sha256&&obj.sha256===wr.object_sha256&&target.object.endsWith("/"+d.object));
 ok("new original endpoint contract "+m,S(target.endpoints)===S(d.endpoints)&&S(wr.endpoints)===S(d.endpoints)&&S(target.axioms)===S(wr.axioms));
 ok("new original local receipt binding "+m,wr.receipt===root+"execution.json"&&H(texts[wr.receipt])===wr.receipt_sha256);
 const expectedImport="import "+m+"\n"+d.endpoints.map(e=>"#print axioms "+e+"\n").join("");
 ok("new original imported audit body "+m,texts[root+"AuditTarget0.lean"]===expectedImport&&H(texts[root+"AuditTarget0.lean"])===target.audit_source_sha256);
 const acts=[...local.actions,local.full_type_audit];
 ok("four original action record copies "+m,acts.length===4&&S(acts)===S(native.actions)&&S(acts.slice(0,3))===S([target.build,target.replay,target.endpoint_audit]));
 for(const a of acts){
  const short=root+a.name+".log";ok("original action log "+m+"/"+a.name,texts[short]!==undefined&&H(texts[short])===a.log_sha256&&a.log.endsWith("/"+short));
  ok("original action passed under bounds "+m+"/"+a.name,a.status==="passed"&&a.exit_code===0&&a.wall_timeout===false&&a.LEAN_NUM_THREADS==="1"&&a.cpu_affinity.length===1&&a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1200&&a.address_space_limit_bytes===8589934592);
 }
 const fullAxioms=parseAxioms(texts[root+"explicit-full-type-and-axiom-audit.log"]);
 ok("complete original full-type axiom output "+m,S(fullAxioms)===S(target.axioms)&&Object.keys(fullAxioms).length===d.endpoints.length);
 ok("complete original build axiom output "+m,S(parseAxioms(texts[root+"strict-build-0.log"]))===S(target.build_axioms));
 ok("complete original imported axiom output "+m,S(parseAxioms(texts[root+"audit-imported-endpoints-0.log"]))===S(target.axioms));
 ok("standard original axioms only "+m,Object.values(target.axioms).every(xs=>xs.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))));
 contracts.push({index:i,module:m,original,source_member:srcMember,source_sha256:d.source_sha256,source_bytes:U(texts[srcMember]),object_member:objMember,object_sha256:obj.sha256,object_bytes:obj.bytes,target_receipt:root+"target-0.json",target_receipt_sha256:H(texts[root+"target-0.json"]),local_receipt:root+"execution.json",local_receipt_sha256:H(texts[root+"execution.json"]),audit_source:auditMember,audit_source_sha256:d.audit_sha256,audit_log:root+"explicit-full-type-and-axiom-audit.log",audit_log_sha256:H(texts[root+"explicit-full-type-and-axiom-audit.log"]),endpoints:d.endpoints,expected_axioms:target.axioms,actions:acts});
}
ok("exact original33 container",binary[3].bytes===18797714&&binary[3].sha256==="5ba9ff56320e0b13dbc0b2eb0763333e511d7fb17df660d467217e07486e3693");
ok("new3/full4/original12 only",contracts.length===3&&contracts.reduce((n,x)=>n+x.endpoints.length,0)===4&&contracts.reduce((n,x)=>n+x.actions.length,0)===12);
ok("exact original boolean no-replay schema",whole.accepted_dependency_compilation===false&&whole.accepted_dependency_replay===false&&p.stage.Lean_invocations===0&&p.stage.native_phases_repeated===false&&p.stage.full_type_audits_repeated===false);
ok("isolated canonical boundary",whole.canonical_full_gate_pass===false&&whole.native_ledger_entries_created===false&&whole.p196_status==="UNDECIDED");
return {contracts,whole,review:{schema:1,status:"PASS_ORIGINAL_FINAL_THREE_CONTRACT_AND_CUMULATIVE36_CUSTODY_RECORDS",checks_count:checks.length,all_pass:true,checks,raw_original_frames:36,original_objects:3,original_new_actions:12,cumulative_original_actions:144,source_or_native_actions:0,binary_payload_downloads_by_reviewer:0,archive_downloads_by_reviewer:0,receipt_boolean_schema_note:"native_phases_repeated and full_type_audits_repeated are exact boolean false in the unchanged original source and receipt; Lean_invocations is numeric zero"}};
}
