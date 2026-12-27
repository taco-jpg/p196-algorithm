function verifyQ17EightStrengthening(input,H){
  const {before,after}=input,checks=[];
  const add=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(a,b)=>H.canon(a)===H.canon(b);
  const record=JSON.parse(after["SEVEN_ZERO_STRENGTHENING.json"]);
  const contract=JSON.parse(after["EXACT_ENDPOINT_CONTRACT.json"]);
  const priorContract=JSON.parse(before["EXACT_ENDPOINT_CONTRACT.json"]);
  const sp=contract.source.file,ap=contract.audit.file;
  add("source_before_binding",eq(H.fingerprint(before[sp]),record.source_before));
  add("source_after_binding",eq(H.fingerprint(after[sp]),record.source_after));
  add("audit_before_binding",eq(H.fingerprint(before[ap]),record.audit_before));
  add("audit_after_binding",eq(H.fingerprint(after[ap]),record.audit_after));
  add("exact_seven_operations",record.operations.length===7);
  let s=before[sp],a=before[ap];
  for(let i=0;i<record.operations.length;i++){
    const o=record.operations[i],t=o.file==="source"?s:a;
    add("forward_unique_"+i,t.split(o.before).length-1===1);
    add("forward_utf8_offset_"+i,H.utf8(t.slice(0,t.indexOf(o.before))).length===o.before_utf8_offset);
    const n=t.replace(o.before,o.after);if(o.file==="source")s=n;else a=n;
  }
  add("whole_source_forward",s===after[sp]);add("whole_audit_forward",a===after[ap]);
  for(let i=record.operations.length-1;i>=0;i--){
    const o=record.operations[i];let t=o.file==="source"?s:a;
    const target=o.after||o.inverse_following_anchor;
    add("inverse_unique_"+i,t.split(target).length-1===1);
    t=o.after?t.replace(o.after,o.before):t.replace(target,o.before+target);
    if(o.file==="source")s=t;else a=t;
  }
  add("whole_source_inverse",s===before[sp]);add("whole_audit_inverse",a===before[ap]);
  for(const[p,t]of Object.entries(before))add("preserved_early_"+p,after["history/eleven_rows/"+p]===t);
  add("removed_tuple",eq(record.removed_tuple,[7,14,8,17,0,0,0]));
  add("retained_zero_tuple",eq(record.retained_all_zero_tuple,[6,12,4,9,0,0,0]));
  add("current_five_rows",contract.new_necessary_rows.two.length===5);
  add("current_ten_rows",contract.new_necessary_rows.three.length===10);
  add("removed_tuple_absent",!contract.new_necessary_rows.three.some(r=>eq(r,record.removed_tuple)));
  add("zero_six_tuple_preserved",contract.new_necessary_rows.three.some(r=>eq(r,record.retained_all_zero_tuple)));
  add("exact_old_telescope",contract.public_telescope===priorContract.public_telescope);
  add("exact_old_public_source_type",contract.complete_source_type===priorContract.complete_source_type);
  add("prior_source_conclusion",contract.retained_prior_source_type===priorContract.retained_prior_source_type);
  add("prior_literal_conclusion",contract.retained_prior_literal_audit_type===priorContract.retained_prior_literal_audit_type);
  add("source_full_type_present",after[sp].includes(contract.complete_source_type));
  add("audit_full_type_present",after[ap].includes(contract.complete_literal_audit_type));
  add("original_17_14_5",contract.original_binders===17&&contract.original_premises===14&&contract.original_conclusion_implications===5);
  add("no_added_public_premise",Array.isArray(contract.additional_public_premises)&&contract.additional_public_premises.length===0);
  add("same_predecessor_join",after[sp].includes("have hP19relation := (hJoinThree hU18three).2")&&after[sp].includes("have hp19 : columnSum p W 19 = 15 := by rw [hP19relation, hu19]"));
  add("new_growth_lower_bound",after[sp].includes("have hu20lo : 5 ≤ U 20 := by omega"));
  add("two_zero_high_quotients",after[sp].includes("have te20linear : T U L 20 = 2 * U 20 + carry U (L - 21) := by omega"));
  add("no_new_model_or_native",record.native_executed===false);
  add("new_helper_once",(after[sp].match(/^private theorem incoming_eight_three_seven_zero_impossible/gm)||[]).length===1);
  return {schema:1,status:checks.every(c=>c.pass)?"PASS_AUTHOR_STRUCTURAL_DATA":"FAIL",check_count:checks.length,failed:checks.filter(c=>!c.pass),checks};
}
function verifyQ17SixZero(input,H){
 const {before,after}=input,checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>H.canon(a)===H.canon(b);
 const d=JSON.parse(after["SIX_ZERO_STRENGTHENING.json"]),c=JSON.parse(after["EXACT_ENDPOINT_CONTRACT.json"]),b=JSON.parse(before["EXACT_ENDPOINT_CONTRACT.json"]),sp=c.source.file,ap=c.audit.file;
 add("source_before",eq(H.fingerprint(before[sp]),d.source_before));add("audit_before",eq(H.fingerprint(before[ap]),d.audit_before));
 add("source_after",eq(H.fingerprint(after[sp]),d.source_after));add("audit_after",eq(H.fingerprint(after[ap]),d.audit_after));
 let s=before[sp],a=before[ap];add("seven_operations",d.operations.length===7);
 for(let i=0;i<d.operations.length;i++){const o=d.operations[i],t=o.file==="source"?s:a;add("forward_unique_"+i,t.split(o.before).length===2);add("forward_offset_"+i,H.utf8(t.slice(0,t.indexOf(o.before))).length===o.before_utf8_offset);const n=t.replace(o.before,o.after);if(o.file==="source")s=n;else a=n;}
 add("whole_source_forward",s===after[sp]);add("whole_audit_forward",a===after[ap]);
 for(let i=d.operations.length-1;i>=0;i--){const o=d.operations[i];let t=o.file==="source"?s:a;const target=o.after||o.inverse_following_anchor;add("inverse_unique_"+i,t.split(target).length===2);t=o.after?t.replace(o.after,o.before):t.replace(target,o.before+target);if(o.file==="source")s=t;else a=t;}
 add("whole_source_inverse",s===before[sp]);add("whole_audit_inverse",a===before[ap]);
 for(const[p,t]of Object.entries(before))add("history_exact_"+p,after["history/ten_rows/"+p]===t);
 add("five_plus_nine",c.new_necessary_rows.two.length===5&&c.new_necessary_rows.three.length===9);
 add("six_zero_removed",!c.new_necessary_rows.three.some(r=>eq(r,[6,12,4,9,0,0,0])));
 add("exact_original_telescope",c.public_telescope===b.public_telescope);
 add("exact_public_source_type",c.complete_source_type===b.complete_source_type);
 add("entire_Case_source_type",c.retained_prior_source_type===b.retained_prior_source_type);
 add("entire_Case_literal_type",c.retained_prior_literal_audit_type===b.retained_prior_literal_audit_type);
 add("current_full_literal_present",after[ap].includes(c.complete_literal_audit_type));
 add("original_17_14_5",c.original_binders===17&&c.original_premises===14&&c.original_conclusion_implications===5&&eq(c.additional_public_premises,[]));
 const peer=after["peer_future_helper/HELPER.lean.txt"],p=JSON.parse(after["PEER_FUTURE_HELPER_BINDING.json"]);
 add("exact_peer_helper",after[sp].includes(peer)&&eq(H.fingerprint(peer),p.identity));
 add("peer_helper_offset",after[sp].slice(p.target_char_start,p.target_char_start+peer.length)===peer&&H.utf8(after[sp].slice(0,p.target_char_start)).length===p.target_byte_start);
 add("peer_helper_owner",p.author==="/root/audit_existing"&&p.compiled===false&&p.independent_source_approval===null);
 add("incoming_fragment_exact",after[sp].includes(after["preparation/SIX_ZERO_INCOMING.lean.txt"]));
 add("same_P19_join",after[sp].includes("have hp19 : columnSum p W 19 = 14 := by rw [hP19relation, hu19]"));
 add("same_future_join",after[sp].includes("hg h0 h1 hSmall hQ18ten hq19 hq20 hQl19one hBl19 hCl19"));
 add("no_source_execution",d.native_executed===false&&d.helper_compiled===false);
 return {schema:1,status:checks.every(c=>c.pass)?"PASS_AUTHOR_STRUCTURAL_DATA":"FAIL",check_count:checks.length,failed:checks.filter(c=>!c.pass),checks};
}
function verifyQ17EightPacket(files,H){
  const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>H.canon(a)===H.canon(b),json=p=>JSON.parse(files[p]),pin=s=>H.fingerprint(s);
  const contract=json("EXACT_ENDPOINT_CONTRACT.json"),scope=json("SOURCE_SCOPE.json"),closure=json("EXACT_SOURCE_CLOSURE.json");
  const source=files[contract.source.file],audit=files[contract.audit.file],providerPath="case_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt",provider=files[providerPath];
  const review=json("case_review/INDEPENDENT_SOURCE_REVIEW.json"),claim=json("CLAIM_SNAPSHOT.json");
  for(const row of json("DATA_INPUT_BINDINGS.json").rows){
    add("whole_input_present:"+row.path,typeof files[row.path]==="string");
    if(typeof files[row.path]!=="string")continue;const p=pin(files[row.path]);
    add("whole_input_bytes:"+row.path,p.bytes===row.bytes);
    add("whole_input_sha256:"+row.path,p.sha256===row.sha256);
    add("whole_input_git:"+row.path,p.git_blob_sha1===row.git_blob_sha1&&p.mode===row.mode);
  }
  add("exact_current_source",pin(source).bytes===130473&&pin(source).sha256==="c2c1ff5d0c0a29d0641fb09894d63d437ef0e5709862792cf800c90e7d8c7270");
  add("exact_current_audit",pin(audit).bytes===18071&&pin(audit).sha256==="c488d4dbce42bbbd2e9a3e1323e055f1ad072950218a8003cc6615deeab4f7f7");
  add("source_contract_binding",eq(pin(source),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,contract.source[k]]))));
  add("audit_contract_binding",eq(pin(audit),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,contract.audit[k]]))));
  add("single_direct_Case_import",eq((source.match(/^import .+$/gm)||[]),["import "+review.module]));
  add("audit_imports_current_target",audit.startsWith("import "+contract.module+"\n"));
  add("public_source_type_exact",source.includes("theorem "+contract.endpoint.split(".").at(-1)+contract.complete_source_type+" := by"));
  add("public_literal_type_exact",audit.includes("example"+contract.complete_literal_audit_type+" := by"));
  add("original_17_14_5",contract.original_binders===17&&contract.original_premises===14&&contract.original_conclusion_implications===5);
  add("no_added_public_premises",eq(contract.additional_public_premises,[]));
  add("same_public_telescope",contract.public_telescope.replace(/ :\n$/,"")===review.public_telescope);
  add("delimiter_qualification",contract.type_serialization.public_telescope_includes_trailing_colon_newline===true&&contract.type_serialization.prior_case_review_excludes_that_delimiter===true);
  const arrows="    columnSum d L 4 = 9 → columnSum d L 5 = 8 →\n    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →";
  add("source_five_original_arrows",contract.complete_source_type.startsWith(contract.public_telescope+arrows));
  add("audit_five_original_arrows",contract.complete_literal_audit_type.startsWith(contract.public_telescope+arrows));
  add("retained_complete_Case_source_type",contract.retained_prior_source_type===review.complete_source_type);
  add("retained_complete_Case_literal_type",contract.retained_prior_literal_audit_type===review.complete_literal_audit_type);
  add("source_keeps_entire_Case_conclusion",contract.complete_source_type.includes(review.complete_source_type.slice(contract.public_telescope.length+arrows.length)));
  add("audit_keeps_entire_Case_conclusion",contract.complete_literal_audit_type.includes(review.complete_literal_audit_type.slice(contract.public_telescope.length+arrows.length)));
  add("source_no_sorry_admit_axiom",!/(^|\s)(sorry|admit|axiom)(\s|$)/m.test(source));
  add("audit_no_sorry_admit_axiom",!/(^|\s)(sorry|admit|axiom)(\s|$)/m.test(audit));
  add("no_unavailable_by_contra",!source.includes("by_contra"));
  add("strict_source_options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"));
  add("no_warning_disabled",!source.includes("warningAsError false")&&!source.includes("linter.unusedVariables false"));
  add("source_axiom_print",source.includes("#print axioms "+contract.endpoint.split(".").at(-1)));
  add("literal_axiom_print",audit.includes("#print axioms "+contract.endpoint));
  const copies=json("EXACT_PRIVATE_COPIES.json");add("exact_37_private_copies",copies.count===37&&copies.rows.length===37);
  for(const row of copies.rows){
    const t=files[row.target_file],p=files[row.provider_file],bytes=H.utf8(t).slice(row.target_byte_start,row.target_byte_start+row.bytes),pb=H.utf8(p).slice(row.provider_byte_start,row.provider_byte_start+row.bytes);
    add("copy_current_bytes:"+row.name,eq(bytes,pb));
    add("copy_body_sha256:"+row.name,H.sha256bytes(bytes)===row.sha256);
    add("copy_provider_offset:"+row.name,H.utf8(p.slice(0,row.provider_char_start)).length===row.provider_byte_start);
    add("copy_current_offset:"+row.name,H.utf8(t.slice(0,row.target_char_start)).length===row.target_byte_start);
    add("copy_decl_name:"+row.name,t.slice(row.target_char_start).startsWith("private theorem "+row.name));
  }
  const decl=json("DECLARATION_HEADERS.json"),actual=[...source.matchAll(/^(private )?(theorem|def|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
  add("exact_61_declarations",decl.count===61&&actual.length===61);
  add("exact_private_public_counts",decl.private_theorems===58&&decl.definitions===2&&decl.public_theorems===1);
  for(let i=0;i<decl.headers.length;i++){const row=decl.headers[i],m=actual[i];
    add("header_name:"+row.name,!!m&&m[3]===row.name&&m.index===row.char_start);
    add("header_complete:"+row.name,source.slice(row.char_start,row.char_start+row.header.length)===row.header&&eq(pin(row.header),row.header_identity));
    add("header_byte_offset:"+row.name,H.utf8(source.slice(0,row.char_start)).length===row.byte_start);
  }
  const lemmas=json("NEW_LEMMA_BINDINGS.json");add("twentyone_private_helpers",lemmas.count===21&&lemmas.adapted_prefix_count===1&&lemmas.other_new_private_count===19&&lemmas.peer_private_copy_count===1);
  for(const row of lemmas.rows){
    add("new_helper_whole:"+row.name,source.slice(row.char_start,row.char_start+row.body_text.length)===row.body_text);
    add("new_helper_binding:"+row.name,eq(pin(row.body_text),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,row[k]]))));
  }
  const comp=json("SOURCE_COMPOSITION.json"),adapt=comp.adapted_private_prefix;
  add("adapted_prefix_original_present",provider.includes(adapt.original_prefix));
  add("adapted_prefix_current_present",source.includes(adapt.current));
  const oldProof=adapt.original_prefix.slice(adapt.original_prefix.indexOf(":= by\n")+6),newProof=adapt.current.slice(adapt.current.indexOf(":= by\n")+6);
  add("adapted_private_proof_prefix_exact",newProof===oldProof+"  exact ⟨hV20, hP17, hA17, hAl18⟩\n");
  add("public_history_prefix_exact_provider",provider.includes(comp.public_same_history_prefix.provider_text));
  add("public_history_prefix_exact_target",source.includes(comp.public_same_history_prefix.exact_current_text));
  add("public_history_only_local_label",comp.public_same_history_prefix.provider_text.replace("hIncomingOne","_hIncomingOne")===comp.public_same_history_prefix.exact_current_text);
  add("generic_proof_not_rederived",comp.generic_reuse.proof_rederived===false&&comp.generic_reuse.index===21);
  const apis=json("CURRENT_API_BINDINGS.json");add("sixteen_exact_APIs",apis.count===16&&apis.headers.length===16);
  for(const row of apis.headers){
    const body=files[row.provider_file];
    add("API_complete_provider:"+row.name,typeof body==="string"&&eq(pin(body),row.provider_identity));
    add("API_exact_header:"+row.name,body.slice(row.provider_char_start,row.provider_char_start+row.header.length)===row.header);
    add("API_header_hash:"+row.name,eq(pin(row.header),row.header_identity));
    add("API_byte_offset:"+row.name,H.utf8(body.slice(0,row.provider_char_start)).length===row.provider_byte_start);
    add("API_used_name:"+row.name,source.includes(row.name));
  }
  const accepted=json("case_source/accepted_context/accepted_imports.json"),priorClosure=json("case_source/accepted_context/EXACT_SOURCE_CLOSURE.json");
  add("accepted_manifest59",accepted.imports.length===59&&Array.isArray(accepted.records)&&accepted.records.length===0);
  add("accepted_manifest_binding",eq(pin(files[closure.accepted_manifest.file]),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,closure.accepted_manifest[k]]))));
  add("scope_59_1_1",closure.accepted_inputs===59&&closure.pending_dependencies===1&&closure.new_modules===1&&closure.endpoints===1);
  add("closure_61_98_5",closure.total_nodes===61&&closure.project_edges===98&&closure.standard_edges===5);
  add("accepted_graph_exact",eq(closure.accepted_graph,priorClosure.accepted_graph));
  add("pending_graph_exact",eq(closure.pending_graph,priorClosure.target_graph));
  add("target_import_exact",eq(closure.target_graph,{[contract.module]:[review.module]}));
  add("whole_graph_exact_union",eq(closure.graph,{...priorClosure.graph,[contract.module]:[review.module]}));
  add("graph_node_count",Object.keys(closure.graph).length===61);
  add("graph_project_edge_count",Object.values(closure.graph).flat().filter(n=>n.startsWith("P196.")).length===98);
  add("graph_standard_edge_count",Object.values(closure.graph).flat().filter(n=>n==="Std"||n.startsWith("Std.")).length===5);
  const visited=new Set(),active=new Set();let acyclic=true,unknown=[];
  function visit(n){if(active.has(n)){acyclic=false;return;}if(visited.has(n))return;if(!(n in closure.graph)){if(!(n==="Std"||n.startsWith("Std.")))unknown.push(n);return;}active.add(n);for(const d of closure.graph[n])visit(d);active.delete(n);visited.add(n);}
  visit(contract.module);add("graph_acyclic",acyclic);add("graph_no_unknown_project_import",unknown.length===0);add("graph_complete_reachable61",visited.size===61);
  for(const row of accepted.imports){
    add("accepted_graph_record:"+row.module,eq(row.imports,closure.accepted_graph[row.module]));
    add("accepted_source_identity:"+row.module,Number.isInteger(row.source.bytes)&&row.source.bytes>0&&/^[0-9a-f]{64}$/.test(row.source.sha256));
    add("accepted_object_identity:"+row.module,Number.isInteger(row.object.bytes)&&row.object.bytes>0&&/^[0-9a-f]{64}$/.test(row.object.sha256));
    add("accepted_authority_present:"+row.module,!!row.original_acceptance);
  }
  const admission=json("case_source/accepted_context/eighteenth_admission/ROOT_NATIVE_ACCEPTANCE.json");
  add("genuine_Eighteenth_admission",admission.native_acceptance===true&&admission.status==="ROOT_ACCEPTED_EXACT_EIGHTEENTH_CARRY_MODULO_NATIVE_ORIGINAL");
  add("accepted59_admission_graph",admission.source_closure.nodes===59&&admission.source_closure.project_edges===96&&admission.source_closure.standard_edges===5);
  const gen=json("authority/GenericMirrorTail_NATIVE_ACCEPTANCE.json"),gm=accepted.imports.find(r=>r.module.endsWith("ZeroGapGrowingNineMirrorTailForcesHighCut")),gt=gen.targets.find(r=>r.module===gm.module);
  add("genuine_generic_admission",gen.status==="GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"&&gen.accepted_modules===2);
  add("generic_source_exact",pin(files["reference/GenericMirrorTail.lean.txt"]).sha256===gm.source.sha256&&gt.source.sha256===gm.source.sha256);
  add("generic_original_member",gt.source.git_blob_sha1==="65c2c085d655f63545e42b883d2e317446b351ed");
  const incoming=accepted.imports.find(r=>r.module.endsWith("OuterElevenTenNinthEightContinuation"));
  add("SAME_incoming_source_exact",pin(files["reference/AcceptedIncomingEightContinuation.lean.txt"]).sha256===incoming.source.sha256);
  const transfer=json("authority/MatchedTransfer_NATIVE_ADMISSION.json");
  add("accepted_private_transfer_status",transfer.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL3_TYPE_AXIOM");
  add("accepted_private_transfer_source",pin(files["case_source/prior_source/history/f2ae/reference/AcceptedNineCorridor.lean.txt"]).sha256===transfer.source.sha256);
  add("pending_Case_not_admitted",json("PENDING_DEPENDENCIES.json").dependencies.length===1&&json("PENDING_DEPENDENCIES.json").dependencies[0].native_acceptance===null);
  add("current_Case_genuine_review",review.status==="PASS_UNCOMPILED"&&review.candidate.commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e");
  add("current_Case_source_review_binding",review.source.sha256===pin(provider).sha256&&review.source.bytes===pin(provider).bytes);
  add("current_Case_audit_review_binding",review.audit.sha256===pin(files["case_source/draft/FullTypeAudit.lean.txt"]).sha256);
  add("current_Case_source_review_not_native",review.native_acceptance===null&&review.compiled===false);
  const failure=json("case_source/original_failure/FAILURE_ASSESSMENT.json"),cost=json("case_source/COST_DIAGNOSIS.json");
  add("actual_old_compile_timeout",failure.status==="FAILED_NATIVE_COMPILE_TIMEOUT_ORIGINAL_RECOVERED"&&failure.known_failure.returncode===124&&failure.known_failure.timeout===true);
  add("actual_old_failure_no_object",failure.new_object===null&&failure.successful_replay===null&&failure.imported_audit===null);
  add("actual_old_compile_log_empty",failure.known_failure.compile_log_bytes===0&&files["case_source/original_failure/original/r64-eighteenth-case-exclusion-native/evidence/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.compile.log"]==="");
  add("no_measured_hotspot",cost.observed.hotspot===null&&cost.diagnosis.measured_hotspot===null&&cost.diagnosis.performance_improvement_measured===false);
  const delta=json("case_source/SOURCE_DELTA.json");let restored=provider;
  add("four_current_Case_repair_groups",delta.groups.length===4);
  for(let i=delta.groups.length-1;i>=0;i--){const g=delta.groups[i];add("Case_inverse_unique:"+i,restored.split(g.after).length-1===1);restored=restored.replace(g.after,g.before);}
  add("Case_whole_inverse",restored===files["case_source/prior_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt"]);
  add("Case_public_statement_unchanged",review.public_statement_unchanged===true&&review.public_proof_changed===true&&review.entire_public_suffix_unchanged===false);
  const graft=json("GRAFT_BODY_BINDINGS.json"),evidence=json("GRAFT_READBACK_EVIDENCE.json"),inputGrafts=json("INPUT_GRAFTS.json"),cm=new Map(evidence.case_raw_packet.tree.filter(r=>r.type==="blob").map(r=>["case_source/"+r.path,r])),rm=new Map(evidence.review_raw_packet.tree.filter(r=>r.type==="blob"&&!r.path.startsWith("candidate/")).map(r=>["case_review/"+r.path,r]));
  const pm=new Map(evidence.peer_raw_packet.tree.filter(r=>r.type==="blob").map(r=>["peer_future_helper/"+r.path,r]));
  add("graft_202_plus15_plus12",graft.case_count===202&&graft.review_selected_count===15&&graft.peer_future_count===12&&graft.rows.length===229);
  add("case_raw_exact_parent_commit",evidence.case_raw_commit.sha==="282f9f6f4d76dcd70af709928f0813f8f0c4558e");
  add("review_raw_exact_parent",evidence.review_raw_commit.sha==="416e7f4be5e81ee4423839af5317faf8a5c1c96a"&&evidence.review_raw_commit.parents.length===1&&evidence.review_raw_commit.parents[0].sha===evidence.case_raw_commit.sha);
  add("raw_trees_complete",evidence.case_raw_packet.truncated===false&&evidence.review_raw_packet.truncated===false);
  for(const row of graft.rows){const actual=cm.get(row.path)||rm.get(row.path)||pm.get(row.path);
    add("graft_path:"+row.path,!!actual);
    add("graft_git:"+row.path,actual?.sha===row.git_blob_sha1);
    add("graft_mode_size:"+row.path,actual?.mode===row.mode&&actual?.size===row.bytes);
    if(typeof files[row.path]==="string")add("selected_graft_whole:"+row.path,pin(files[row.path]).git_blob_sha1===row.git_blob_sha1&&pin(files[row.path]).bytes===row.bytes);
  }
  const cr=graft.rows.filter(r=>r.path.startsWith("case_source/")).map(r=>({...r,path:r.path.slice(12)})),rr=graft.rows.filter(r=>r.path.startsWith("case_review/")).map(r=>({...r,path:r.path.slice(12)}));
  const ct=H.buildGitTree(cr,H),rt=H.buildGitTree(rr,H);
  add("whole_Case_packet_reconstructed",ct.sha==="60f54b31d629f4b2e9101adb6e1a7820f1b397ad"&&ct.sha===evidence.case_raw_packet.sha);
  add("selected_review_tree_reconstructed",rt.sha===inputGrafts.grafts[1].selected_packet_tree);
  const reviewEntries=rr.map(r=>({path:r.path,mode:r.mode,type:"blob",sha:r.git_blob_sha1}));reviewEntries.push({path:"candidate",mode:"040000",type:"tree",sha:ct.sha});
  add("complete_genuine_review_reconstructed",H.hashEntries(reviewEntries,H)===evidence.review_raw_packet.sha);

  const peerRows=graft.rows.filter(r=>r.path.startsWith("peer_future_helper/")).map(r=>({...r,path:r.path.slice(19)})),peerTree=H.buildGitTree(peerRows,H),peerBinding=json("PEER_FUTURE_HELPER_BINDING.json");
  add("peer_complete_tree_reconstructed",peerTree.sha==="53a356b24be03f729548d4d4d725b503c9bf0040"&&peerTree.sha===evidence.peer_raw_packet.sha&&peerRows.length===12);
  add("peer_raw_exact_parent",evidence.peer_raw_commit.sha==="6f706bf648f7d69947e8b1b5ee600d66a7c59aa8"&&evidence.peer_raw_commit.parents.length===1&&evidence.peer_raw_commit.parents[0].sha==="f8bdcb468c5cb04b56ebb1265e95fa4af99eb383");
  add("peer_raw_tree_complete",evidence.peer_raw_packet.truncated===false);
  add("peer_exact_current_helper",source.includes(files[peerBinding.source_file])&&eq(pin(files[peerBinding.source_file]),peerBinding.identity));
  add("peer_exact_source_binding",peerBinding.author==="/root/audit_existing"&&peerBinding.compiled===false&&peerBinding.independent_source_approval===null&&peerBinding.source_graph_node_added===false);
  const peerReport=json("peer_future_helper/AUTHOR_DATA_CHECKS.json");
  add("peer42_preserved_structural_only",peerReport.check_count===42&&peerReport.failed.length===0&&peerReport.Lean_execution===0&&peerReport.mathematical_proof_execution===0&&peerReport.native_acceptance===null);
  add("peer_readback_whole_binding",pin(files["authority/PeerFuture_SOURCE_READBACK.json"]).sha256==="d2651f1f2fdc27bbf646d1526554fc3b3f3016db3d93875a55494ec70299ca95");
  add("peer_prior_source_exact",files["peer_future_helper/reference/CURRENT_Q17_SOURCE.lean.txt"]===files["history/ten_rows/"+contract.source.file]);
  add("own_peer_private_authorship_counts",lemmas.rows.filter(r=>r.author==="/root/audit_existing").length===1&&lemmas.rows.filter(r=>r.author==="/root/uniform_gluing").length===20);
  const rows=contract.new_necessary_rows;
  add("row_order_exact",eq(rows.order,["U19","T19","R19","Q19","Uback20","Tback20","Rback20"]));
  add("five_plus_nine_support",rows.two.length===5&&rows.three.length===9);
  function definition(name,rs){return "def "+name+" (x v w q a b c : Nat) : Prop :=\n"+rs.map(r=>"  ("+["x","v","w","q","a","b","c"].map((n,i)=>n+" = "+r[i]).join(" ∧ ")+")").join(" ∨\n");}
  add("exact_five_definition",source.includes(definition("EightTwoNineteenthRows",rows.two)));
  add("exact_nine_definition",source.includes(definition("EightThreeNineteenthRows",rows.three)));
  const args=["columnSum d L 19","T (columnSum d L) L 19","R (columnSum d L) L 19","Q (columnSum d L) L 19","carry (columnSum d L) (L - 20)","carry (T (columnSum d L) L) (L - 20)","carry (R (columnSum d L) L) (L - 20)"];
  const literal=r=>"("+args.map((n,i)=>"("+n+") = "+r[i]).join(" ∧ ")+")";
  for(const [group,rs]of [["two",rows.two],["three",rows.three]])for(let i=0;i<rs.length;i++){
    add("literal_row_"+group+"_"+i,audit.includes(literal(rs[i])));
    add("source_row_"+group+"_"+i,source.includes("("+["x","v","w","q","a","b","c"].map((n,j)=>n+" = "+rs[i][j]).join(" ∧ ")+")"));
  }
  add("removed_seven_zero_absent",!audit.includes(literal([7,14,8,17,0,0,0])));
  add("removed_six_zero_absent",!audit.includes(literal([6,12,4,9,0,0,0])));
  add("rows_unique",new Set([...rows.two,...rows.three].map(r=>H.canon(r))).size===14);
  add("rows_no_realizability_claim",contract.no_realizability_assertion===true&&scope.no_realizability_claim===true);
  const inputOrder=json("STRENGTHENING_INPUT_ORDER.json"),before={},ten={};
  for(const p of inputOrder.eleven_rows_before)before[p]=files["history/eleven_rows/"+p];
  for(const p of inputOrder.ten_rows_before)ten[p]=files["history/ten_rows/"+p];
  const strengthened=verifyQ17EightStrengthening({before,after:ten},H),sealedStrengthened=json("SEVEN_ZERO_DATA_CHECKS.json");
  add("exact_55_strengthening_records_reproduced",eq(strengthened,sealedStrengthened));
  for(const c of strengthened.checks)add("seven_strengthening:"+c.name,c.pass);
  const six=verifyQ17SixZero({before:ten,after:files},H);
  add("exact_61_six_strengthening_records_reproduced",eq(six,json("SIX_ZERO_DATA_CHECKS.json")));
  for(const c of six.checks)add("six_strengthening:"+c.name,c.pass);
  add("six_incoming_private_fragment_exact",source.includes(files["preparation/SIX_ZERO_INCOMING.lean.txt"]));
  add("six_future_peer_exact",source.includes(files["peer_future_helper/HELPER.lean.txt"]));
  add("six_same_future_join",source.includes("hg h0 h1 hSmall hQ18ten hq19 hq20 hQl19one hBl19 hCl19"));
  add("six_current_definition_strengthening",json("SIX_ZERO_STRENGTHENING.json").removed_tuple?.join(",")==="6,12,4,9,0,0,0");
  add("SAME_grandparent_extracted_once",source.includes("grand_eight_seventeenth_frame (columnSum a V) (columnSum p W) V"));
  add("SAME_predecessor_selected",source.includes("incoming_eight_nineteenth_frame (columnSum p W) (columnSum d L) W"));
  add("SAME_future_selected",source.includes("future_eight_nineteenth_data (Q (columnSum d L) L) L hQad hBad"));
  add("internal_width23",source.includes("have hL23 : 23 ≤ L := by omega"));
  add("mirror_s21_SAME_join",source.includes("P U W L 21 hP hU hgP hLW.symm")&&source.includes("(by intro i hi; exact hPU i (by omega))"));
  add("mirror_head_and_low_high_join",source.includes("(by decide) (by omega) (by rw [hP0]; decide) p20 pl21 ph21"));
  add("no_generic_proof_reconstruction",(source.match(/growing_nine_mirror_boundary_forces_high_output_cut/g)||[]).length===1);
  add("two_high_cases_on_SAME_history",source.includes("incoming_future_eight_two_high_impossible")&&source.includes("hp19 hPl20 hp20 hu19 hUl19 hTl19 hRl19 hHigh.1 hHigh.2"));
  add("seven_zero_case_on_SAME_history",source.includes("hPU hp19 hPl20 hu19 hUl19 hZero.1 hZero.2"));
  add("actual_claim_identity",claim.taskId==="p196-r64-fourteen-three-nine-q17-eight-continuation-source"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1);
  add("actual_frozen_claim_times",claim.updatedAt===1798358731699&&claim.expiresAt===1798359631699&&claim.status==="active"&&claim.resultEventId===null);
  add("claim_not_live_assertion",scope.current_claim_is_frozen_issuance_not_live_lease_assertion===true);
  add("historical_early_pending_scope_preserved",json("ROOT_SCOPE.json").full_metadata_pending===true&&scope.early_scope_is_historical===true);
  add("complete_current_status",json("FINAL_STATUS.json").status==="SOURCE_ONLY_UNCOMPILED_COMPLETE_PROVENANCE");
  add("no_self_approval",json("ROLE_AND_EXECUTION_BOUNDARY.json").independent_approval===false&&json("CURRENT_REVIEW_ROUTING.json").current_independent_approval===null);
  add("new_object_and_acceptance_pending",scope.current_native_acceptance===null&&scope.current_new_object===null);
  add("no_model_or_native_action",json("NOVELTY_AND_SCOPE_CHECK.json").new_model_runs===0&&json("NOVELTY_AND_SCOPE_CHECK.json").old_supplier_proofs_reexecuted===0);
  add("no_native_claim_from_DATA",json("ROLE_AND_EXECUTION_BOUNDARY.json").not_executed.native===true&&json("ROLE_AND_EXECUTION_BOUNDARY.json").not_executed.Lean===true);
  return {schema:1,status:checks.every(c=>c.pass)?"PASS_AUTHOR_STRUCTURAL_DATA":"FAIL",check_count:checks.length,failed:checks.filter(c=>!c.pass),checks,scope:{accepted_inputs:59,pending_dependencies:1,new_modules:1,endpoints:1,original_binders:17,original_premises:14,original_conclusion_implications:5,additional_public_premises:0,total_nodes:61,project_edges:98,standard_edges:5},source:pin(source),audit:pin(audit),compiled:false,native_acceptance:false,execution:{Cloud_JavaScript_DATA:true,Lean:false,model:false,project_helper:false,controller:false,original_endpoint:false,ref_change:false}};
}
