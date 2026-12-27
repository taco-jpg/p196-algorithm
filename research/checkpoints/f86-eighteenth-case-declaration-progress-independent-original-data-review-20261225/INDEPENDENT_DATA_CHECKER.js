function reviewDiagnosticOriginalData(F,G,H){
 const C=[],check=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b),J=p=>JSON.parse(F[p]);
 const cur=F["candidate/VERIFY_CASE59_ORIGINAL.js"],old=F["candidate/prior/VERIFY_CASE59_ORIGINAL.js"],D=J("candidate/CHECKER_ADAPTATION.json"),S=J("candidate/SOURCE_BINDINGS.json"),Q=J("candidate/ORIGINAL_VERIFIER_REQUIREMENTS.json"),prior=J("candidate/reference/GENUINE_PRIOR_CODE_REVIEW.json"),src=F["current_source/Source.lean.txt"],review=J("current_source/INDEPENDENT_SOURCE_REVIEW.json");
 check("current_commit",G.raw.sha==="f02175e1f8fd18aadba6e1869ec88c702869c1ca");
 check("sole_current_source_readback_parent",same(G.raw.parents.map(x=>x.sha),["8dad0124d0bca3abc5ab1017023a695d8a3e7b2c"]));
 check("actual_whole_tree",G.raw.tree.sha==="8f53934ab0be47884f9791b5da67c79f6e9e100d");
 check("actual_nine_file_packet",G.packet.truncated===false&&G.packet.sha==="3f2b585cf851fac011ae7f07dc62866f47dfae9c"&&G.packet.tree.filter(x=>x.type==="blob").length===9);
 const rows=Object.entries(F).filter(([p])=>p.startsWith("candidate/")).map(([p,s])=>({path:p.slice(10),...H.fingerprint(s)}));
 for(const r of rows){const x=G.packet.tree.find(x=>x.path===r.path);check("whole_candidate_body:"+r.path,x?.sha===r.git_blob_sha1&&x.mode===r.mode&&x.size===r.bytes&&x.type==="blob");}
 check("whole_packet_rebuilt",H.buildGitTree(rows,H).sha===G.packet.sha);
 check("exact_nine_additions",G.normal.files.length===9&&G.normal.files.every(x=>x.status==="added"&&x.filename.startsWith(G.root+"/")));
 for(const x of G.spine)check("outside_unchanged:"+x.segment,x.outside_equal===true);
 check("current_verifier_pin",same(H.fingerprint(cur),D.after)&&D.after.bytes===23223&&D.after.sha256==="beae7f50665f736b5616caa95c09faa2e4a71a5b4ddc6759f332ddb7d4827bc8");
 check("prior_verifier_pin",same(H.fingerprint(old),D.before)&&D.before.bytes===21604&&D.before.sha256==="e8c94f4cff72adcb21120e9fbe2e6d6a6676872711d5eb8f5b3823b9f8c96878");
 check("genuine_prior_review_actual_blob",H.fingerprint(F["candidate/reference/GENUINE_PRIOR_CODE_REVIEW.json"]).git_blob_sha1==="718938cba7b7cbdc0db7004392f1c8bff19a16cb"&&G.prior_normal.sha==="cf313364f34bb2fbcc7b073fc2898503b3622281"&&G.prior_normal.files.some(x=>x.filename.endsWith("/INDEPENDENT_VERIFIER_REVIEW.json")&&x.sha==="718938cba7b7cbdc0db7004392f1c8bff19a16cb"));
 check("genuine_prior_verifier_binding",prior.verifier.sha256===D.before.sha256&&prior.verifier.bytes===21604);
 check("exact_four_named_operations",same(D.operations.map(x=>x.name),["receipt_schema","current_diagnostic_source_review","exact_limits_and_marker_expectations","strict_diagnostic_prefix_validation"]));
 let forward=old;for(const op of D.operations){const count=forward.split(op.before).length-1;check("unique_forward:"+op.name,count===1);if(count===1)forward=forward.replace(op.before,op.after);}
 let inverse=cur;for(const op of [...D.operations].reverse()){const count=inverse.split(op.after).length-1;check("unique_inverse:"+op.name,count===1);if(count===1)inverse=inverse.replace(op.after,op.before);}
 check("complete_forward_exact",forward===cur);check("complete_inverse_exact",inverse===old);
 check("current_receipt_schema",D.operations[0].after==="p196-r64-eighteenth-case-declaration-progress-native-v1-receipt"&&cur.includes(D.operations[0].after));
 check("current_source_review_path",D.operations[1].after==="diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"&&cur.includes('input.reference["'+D.operations[1].after+'"]'));
 check("genuine_current_source_review_whole_identity",H.fingerprint(F["current_source/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="30a16eba3c9f993f8e4a4dccbb982bb865c22552");
 check("exact_current_source",H.fingerprint(src).sha256===S.source.sha256&&S.source.sha256==="83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7"&&S.source.bytes===107372);
 check("genuine_current_source_review",review.schema===1&&review.status==="PASS_UNCOMPILED"&&review.candidate.commit===S.current_marker_source&&review.source.sha256===S.source.sha256&&review.instrumentation.marker_count===50);
 check("all_required_review_aliases_present",Q.required_current_source_review_aliases.every(x=>Object.hasOwn(review,x))&&review.complete_source_type===review.full_type&&review.complete_literal_audit_type===review.full_literal_type&&typeof review.public_telescope==="string"&&review.original_binders===17&&review.original_premises===14&&review.original_conclusion_implications===5);
 check("same59_scope",same(S.scope,{accepted_inputs:59,new_modules:1,new_endpoints:1,native_stages:3}));
 check("final_gate_controls_head_run_job_pending",["new_native_candidate","new_control_review","new_actual_head","new_actual_run","new_actual_job"].every(k=>S[k]===null));
 check("zero_original_verifier_decoder_execution",Q.original_log_requests===0&&Q.decoder_invocations===0&&Q.success_verifier_invocations===0&&D.checker_invocations===0&&D.decoder_invocations===0&&D.native_execution===0);
 check("strict300_limits_and_same_other_resources",same(Q.limits,{cpu_seconds:300,wall_seconds:300,memory_bytes:8589934592,cpus:1,stack_bytes:67108864}));
 const E={limits:Q.limits},line="P196_CASE59_NATIVE_LIMITS "+H.canon({observed_child_limits:{cpu_seconds:[E.limits.cpu_seconds,E.limits.cpu_seconds],cpus:E.limits.cpus,memory_bytes:[E.limits.memory_bytes,E.limits.memory_bytes],stack_bytes:[E.limits.stack_bytes,E.limits.stack_bytes]},parent_wall_timeout_seconds:E.limits.wall_seconds,schema:"p196-case59-declaration-progress-child-limits-v1"})+"\n";
 const markers=[...src.matchAll(/^  h\.putStr "(P196_CASE59_DECLARATION_PROGRESS [^"\n]+)\\n"$/gm)].map(m=>m[1]+"\n"),prefix=markers.join("");
 check("exact_expected_child_limits_line",line===F["candidate/EXPECTED_CHILD_LIMITS_RECEIPT.txt"]);
 check("exact50_source_marker_lines",markers.length===50&&new Set(markers).size===50&&prefix===F["candidate/EXPECTED_COMPILE_MARKERS.txt"]);
 check("ordered_source_markers_and_completion",markers.slice(0,49).every((x,i)=>x.startsWith("P196_CASE59_DECLARATION_PROGRESS BEGIN "+String(i+1).padStart(2,"0")+" "))&&markers[49]==="P196_CASE59_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49\n");
 check("raw_log_hash_checked_before_prefix_stripping",cur.indexOf('check("native.whole_log_identity:"')<cur.indexOf("let proofLog=log;")&&cur.includes("s.log_sha256===fileMap[logPath]?.sha256"));
 check("raw_projected_stage_pins_preserved",cur.includes('log_identity:Object.fromEntries(Object.entries(fileMap[logPath]).filter(([k])=>k!=="base64"))'));
 check("only_proofLog_is_sliced",D.operations[3].after.includes("let proofLog=log;")&&!D.operations[3].after.includes("log=log.slice")&&D.operations[3].after.includes("proofLog=proofLog.slice(childLimitsLine.length)")&&D.operations[3].after.includes("proofLog=proofLog.slice(markerPrefix.length)"));
 check("resource_receipt_must_be_first_and_unique",D.operations[3].after.includes("proofLog.startsWith(childLimitsLine)")&&D.operations[3].after.includes('proofLog.indexOf("P196_CASE59_NATIVE_LIMITS ",childLimitsLine.length)===-1'));
 check("full_marker_prefix_is_compile_only",D.operations[3].after.includes('if(stage==="compile")')&&D.operations[3].after.includes("proofLog.startsWith(markerPrefix)")&&D.operations[3].after.includes("expectedMarkers.length===50"));
 check("replay_stays_exactly_empty_after_resource_line",D.operations[3].after.includes('if(stage==="official_replay")check("native.same_object_replay_no_output",proofLog==="")'));
 check("anchored_axiom_parser_unchanged",cur.slice(cur.indexOf(" const escape="),cur.indexOf(" for(let i=0;i<3;i++)"))===old.slice(old.indexOf(" const escape="),old.indexOf(" for(let i=0;i<3;i++)")));
 check("original59_objects_runtime_stage_and_graph_logic_unchanged",inverse===old);

 const endpoint=review.endpoint,axioms=["propext","Classical.choice","Quot.sound"],axiom="'"+endpoint+"' depends on axioms: ["+axioms.join(", ")+"]\n";
 const escape=s=>s.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&");
 function independentFormatModel(stage,raw){
  if(typeof raw!=="string"||!raw.startsWith(line)||raw.indexOf("P196_CASE59_NATIVE_LIMITS ",line.length)!==-1)return false;
  let rest=raw.slice(line.length);
  if(stage==="compile"){if(!rest.startsWith(prefix))return false;rest=rest.slice(prefix.length);}
  if(stage==="official_replay")return rest==="";
  const pattern=new RegExp("^'"+escape(endpoint)+"' (?:depends on axioms:\\s*\\[([^\\]]*)\\]|does not depend on any axioms)\\s*$"),match=rest.match(pattern);
  if(!match)return false;const aa=(match[1]||"").split(",").map(x=>x.trim()).filter(Boolean);
  return new Set(aa).size===aa.length&&aa.every(x=>axioms.includes(x))&&!raw.includes("sorryAx");
 }
 const fixtures=[
  ["valid_compile","compile",line+prefix+axiom,true],
  ["valid_replay","official_replay",line,true],
  ["valid_audit","imported_audit",line+axiom,true],
  ["valid_multiline_axiom","compile",line+prefix+axiom.replace(", Classical.choice",",\n Classical.choice"),true],
  ["null_log","compile",null,false],
  ["empty_log","official_replay","",false],
  ["missing_resource_line","compile",prefix+axiom,false],
  ["duplicate_resource_line","compile",line+line+prefix+axiom,false],
  ["resource_not_first","compile","extra\n"+line+prefix+axiom,false],
  ["wrong_measured_cpu","compile",line.replace("[300,300]","[301,301]")+prefix+axiom,false],
  ["wrong_measured_memory","compile",line.replace("[8589934592,8589934592]","[4294967296,4294967296]")+prefix+axiom,false],
  ["wrong_parent_wall","compile",line.replace('timeout_seconds":300','timeout_seconds":301')+prefix+axiom,false],
  ["missing_first_marker","compile",line+markers.slice(1).join("")+axiom,false],
  ["swapped_markers","compile",line+markers[1]+markers[0]+markers.slice(2).join("")+axiom,false],
  ["duplicate_completion","compile",line+prefix+markers[49]+axiom,false],
  ["missing_completion","compile",line+markers.slice(0,49).join("")+axiom,false],
  ["extra_compile_output","compile",line+prefix+"unexpected\n"+axiom,false],
  ["replay_contains_marker","official_replay",line+markers[0],false],
  ["audit_contains_marker","imported_audit",line+markers[0]+axiom,false],
  ["wrong_endpoint","imported_audit",line+axiom.replace(endpoint,endpoint+"_wrong"),false],
  ["extra_axiom","compile",line+prefix+axiom.replace("Quot.sound","sorryAx"),false],
  ["duplicate_axiom","compile",line+prefix+axiom.replace("Quot.sound","propext"),false],
  ["second_axiom_statement","compile",line+prefix+axiom+axiom,false],
  ["trailing_nonwhitespace","imported_audit",line+axiom+"extra\n",false]
 ];
 const formatCases=[];for(const[name,stage,raw,wanted]of fixtures){const observed=independentFormatModel(stage,raw);check("standalone_format_model:"+name,observed===wanted);formatCases.push({name,stage,expected:wanted,observed,synthetic:true});}
 check("future_actual_evidence_required",cur.includes('"BLOCKED_AWAITING_ROOT_ORIGINAL_EVIDENCE"')&&cur.includes('native_acceptance:false')&&cur.includes('original_endpoint_requests:0'));
 const failed=C.filter(x=>!x.pass);
 return{schema:1,status:failed.length?"REJECTED_DIAGNOSTIC_ORIGINAL_DATA_PREPARATION":"PASS_BOUNDED_DIAGNOSTIC_ORIGINAL_DATA_PREPARATION_REVIEW",checks:C,check_count:C.length,failed,standalone_synthetic_format_cases:formatCases,actual_original_verifier_execution:0,actual_decoder_execution:0,native_execution:0,project_execution:0,original_endpoint_requests:0,actual_head:null,actual_run:null,actual_original_output:null,final_control_review:null,native_acceptance:null};
}
