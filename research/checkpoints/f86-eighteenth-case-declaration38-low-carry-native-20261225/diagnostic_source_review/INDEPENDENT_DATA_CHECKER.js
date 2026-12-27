function verifyCase38Independent(input,H) {
  const {files:F,metadata:M}=input;
  const records=[],check=(name,pass,detail=null)=>records.push({name,pass:!!pass,detail});
  const read=p=>{if(typeof F[p]!=="string")throw Error("missing complete input: "+p);return F[p];};
  const json=p=>JSON.parse(read(p)),eq=(a,b)=>H.canon(a)===H.canon(b);
  const pinCache={},pin=p=>pinCache[p]??(pinCache[p]=H.fingerprint(read(p)));
  const same=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
  const srcPath="draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt";
  const source=read(srcPath),old=read("prior/Source.lean.txt"),audit=read("draft/FullTypeAudit.lean.txt");
  const types=json("PUBLIC_TYPES.json"),delta=json("SOURCE_DELTA.json"),scope=json("SOURCE_SCOPE.json");
  const prior=json("prior/INDEPENDENT_SOURCE_REVIEW.json"),closure=json("EXACT_SOURCE_CLOSURE.json");
  const actual=M.packet.tree.filter(r=>r.type==="blob");
  check("actual_candidate_raw_identity",M.raw.sha===M.candidate.commit&&M.raw.tree.sha===M.candidate.whole_tree);
  check("actual_sole_early_parent",M.raw.parents.length===1&&M.raw.parents[0].sha==="397b3e15a5b3b8aa45db87295172dab042f468dd");
  check("actual_packet_identity",M.packet.sha===M.candidate.packet_tree&&M.packet.truncated===false);
  check("exact35_current_paths",actual.length===35&&eq(actual.map(r=>r.path).sort(),Object.keys(F).sort()));
  for(const row of actual)check("actual_whole_body:"+row.path,pin(row.path).bytes===row.size&&pin(row.path).git_blob_sha1===row.sha&&pin(row.path).mode===row.mode);
  const computed=H.buildGitTree(actual.map(r=>({path:r.path,...pin(r.path)})),H);
  check("complete_packet_merkle_binding",computed.sha===M.candidate.packet_tree&&computed.blob_count===35);
  check("complete_packet_bytes",actual.reduce((n,r)=>n+r.size,0)===823513);
  for(const row of json("SOURCE_MANIFEST.json").files)check("manifest:"+row.file,same(pin(row.file),row));
  check("manifest_exact_domain",eq(json("SOURCE_MANIFEST.json").files.map(x=>x.file).sort(),Object.keys(F).filter(p=>p!=="SOURCE_MANIFEST.json").sort()));
  const childNames=["research","checkpoints","f86-eighteenth-case-declaration38-low-carry-source-20261225"];
  for(let i=0;i<3;i++){
    const level=["root","research","checkpoints"][i],before=M.spines["early_"+level],after=M.spines["current_"+level];
    check("raw_spine_hash:"+level,H.hashEntries(before.tree,H)===before.sha&&H.hashEntries(after.tree,H)===after.sha&&!before.truncated&&!after.truncated);
    const outside=t=>t.tree.filter(r=>r.path!==childNames[i]).map(r=>({path:r.path,type:r.type,mode:r.mode,sha:r.sha}));
    check("outside_packet_unchanged:"+level,eq(outside(before),outside(after)));
    const next=i===2?M.candidate.packet_tree:M.spines["current_"+["research","checkpoints"][i]].sha;
    check("current_spine_child:"+level,after.tree.find(r=>r.path===childNames[i])?.sha===next);
  }
  check("root_spine_is_actual_commit",M.spines.current_root.sha===M.raw.tree.sha&&M.spines.early_root.sha===M.earlyRaw.tree.sha);
  const oldRows=new Map(M.earlyPacket.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  const additions=actual.filter(r=>!oldRows.has(r.path)).map(r=>r.path);
  const modifications=actual.filter(r=>oldRows.has(r.path)&&(oldRows.get(r.path).sha!==r.sha||oldRows.get(r.path).mode!==r.mode)).map(r=>r.path);
  check("exact_final_delta",additions.length===28&&eq(modifications,["SOURCE_MANIFEST.json"])&&[...oldRows.keys()].every(p=>F[p]!==undefined));
  check("early_manifest_preserved_whole",pin("history/early/SOURCE_MANIFEST.json").git_blob_sha1===oldRows.get("SOURCE_MANIFEST.json").sha);
  check("source_exact_current_pin",same(pin(srcPath),types.source)&&pin(srcPath).bytes===108458&&pin(srcPath).sha256==="6ea453186d294b648bf0af7395016574d6a90fc1c126f2f55c3c9daf3e5001f3");
  check("old_source_exact_authority",same(H.fingerprint(old),delta.source_before)&&H.fingerprint(old).git_blob_sha1==="a9f943664c17427acce8fb79efd85f43d78d3afc");
  check("delta_five_operations",delta.operations.length===5);
  let forward=old,inverse=source;
  for(const op of delta.operations){check("unique_complete_forward:"+op.id,forward.split(op.before).length===2&&same(H.fingerprint(op.before),op.before_pin)&&same(H.fingerprint(op.after),op.after_pin));forward=forward.replace(op.before,op.after);}
  for(const op of [...delta.operations].reverse()){check("unique_complete_inverse:"+op.id,inverse.split(op.after).length===2);inverse=inverse.replace(op.after,op.before);}
  check("entire_source_forward_inverse",forward===source&&inverse===old&&source.length-old.length===402);
  const markers=json("PHYSICAL_MARKERS.json").markers,decls=json("DECLARATION_BINDINGS.json").declarations;
  check("marker_and_declaration_counts",markers.length===50&&decls.length===49);
  let changed=0;
  for(let i=0;i<50;i++){
    const marker=markers[i];
    check("unchanged_physical_marker:"+String(i+1).padStart(2,"0"),old.split(marker.text).length===2&&source.split(marker.text).length===2&&marker.text.includes('IO.FS.Handle.mk "/dev/stdout" .append')&&marker.text.includes("h.flush"));
    if(i===49)continue;
    const span=s=>s.slice(s.indexOf(marker.text)+marker.text.length,s.indexOf(markers[i+1].text));
    const a=span(old),b=span(source),header=s=>s.slice(0,s.indexOf(":="));
    if(a!==b)changed++;
    check("declaration_boundary_and_scope:"+decls[i].name,header(a)===header(b)&&(a!==b)===(i===37)&&same(H.fingerprint(a),decls[i].before)&&same(H.fingerprint(b),decls[i].after)&&decls[i].index===i+1);
  }
  check("only_private38_changed",changed===1&&decls[37].name==="grand_predecessor_nineteen_bound"&&decls[37].body_changed===true);
  check("prior_private39_repair_exact",decls[38].name==="future_eighteen_eighteen_scalar"&&same(decls[38].before,decls[38].after));
  const publicName=scope.endpoint.split(".").at(-1),publicStart=s=>s.indexOf("theorem "+publicName);
  check("entire_public_suffix_exact",publicStart(old)>0&&source.slice(publicStart(source))===old.slice(publicStart(old)));
  check("complete_literal_audit_exact",audit===read("prior/FullTypeAudit.lean.txt")&&same(pin("draft/FullTypeAudit.lean.txt"),types.audit));
  check("full_type_exact_prior",types.complete_source_type===prior.complete_source_type&&source.includes(types.complete_source_type));
  check("literal_full_type_exact_prior",types.complete_literal_audit_type===prior.complete_literal_audit_type&&audit.includes(types.complete_literal_audit_type));
  check("full_telescope_exact_prior",types.public_telescope===prior.public_telescope&&typeof types.public_telescope==="string");
  check("original17_14_five",types.original_binders===17&&types.original_premises===14&&types.original_conclusion_implications===5&&prior.original_binders===17&&prior.original_premises===14&&prior.original_conclusion_implications===5);
  check("no_new_public_premise",types.additional_public_premises===0&&eq(types.new_public_premises,[]));
  check("same_import_options_namespace",source.slice(0,source.indexOf(markers[0].text))===old.slice(0,old.indexOf(markers[0].text)));
  check("no_new_escape_or_axiom",!/\b(?:sorry|admit|unsafe|implemented_by)\b/.test(source)&&!/^axiom\s/m.test(source));
  const private38=source.slice(source.indexOf(markers[37].text)+markers[37].text.length,source.indexOf(markers[38].text));
  check("same_A_P_V_history_header",private38.includes("(A P : Nat → Nat) (V : Nat)")&&private38.includes("(hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)")&&private38.includes("(hA : Admissible V A) (hV : 19 ≤ V) (hGrowA : carry A V = 1)"));
  check("existing_matched_step_supplies_hLow13",private38.includes("obtain ⟨hA12, hLow13⟩ :=\n    matched_e_step A V 12 2 3"));
  check("explicit_equality_composition",private38.includes("have hAl13 : carry A 13 = 0 := hLow13.trans hAh12"));
  const numerals=[[14,13,9,0],[15,14,9,0],[16,15,9,0],[17,16,18,1]];
  for(const [to,from,value,result]of numerals){
    const term="have hAl"+to+" : carry A "+to+" = "+result+" := by\n    calc\n      carry A "+to+" = (A "+from+" + carry A "+from+") / 10 := row_low A "+from+"\n      _ = "+result+" := by rw [hA"+from+", hAl"+from+"]";
    check("direct_carry_equation:"+to,private38.includes(term)&&private38.indexOf("have hA"+from+" : A "+from+" = "+value)<private38.indexOf(term));
  }
  for(const api of json("CURRENT_API_BINDINGS.json").apis)check("exact_existing_API:"+api.name,old.includes(api.full_declaration)&&source.includes(api.full_declaration)&&same(H.fingerprint(api.full_declaration),api.pin));
  const graph=closure.graph,seen=new Set(),visit=n=>{if(seen.has(n))return;seen.add(n);for(const x of graph[n]||[])if(!x.startsWith("Std"))visit(x);};visit(scope.module);
  let projects=0,standard=0,missing=[];for(const deps of Object.values(graph))for(const d of deps){if(d.startsWith("Std"))standard++;else{projects++;if(!graph[d])missing.push(d);}}
  check("unchanged_closure_authority_pin",pin("EXACT_SOURCE_CLOSURE.json").sha256==="ac76489dd671d4de49eef6566a72cc4c54bb3fd086b7f6402775b7d627eecef0");
  check("actual_graph60_97_5",Object.keys(graph).length===60&&projects===97&&standard===5&&missing.length===0&&seen.size===60);
  check("accepted59_target1_graph_join",Object.keys(closure.accepted_graph).length===59&&Object.keys(closure.target_graph).length===1&&eq(graph,{...closure.accepted_graph,...closure.target_graph}));
  check("source_import_is_target_graph",eq(source.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7)),closure.target_graph[scope.module]));
  check("historical_closure_label_retained",closure.baseline_source_commit==="282f9f6f4d76dcd70af709928f0813f8f0c4558e"&&scope.history_qualification.includes("historical"));
  check("current_59_input_scope",scope.accepted_inputs===59&&scope.total_nodes===60&&scope.project_edges===97&&scope.standard_edges===5&&scope.new_modules===1&&scope.full_endpoints===1);
  check("resources_and_marker_contract_unchanged",scope.resources_changed===false&&eq(scope.limits,{memory_bytes:8589934592,cpu_seconds:300,wall_seconds:300,cpus:1,stack_bytes:67108864})&&scope.physical_markers_unchanged===50);
  check("source_only_status",types.compiled===false&&types.native_acceptance===null&&scope.performance_measured===false&&Object.values(scope.execution).every(x=>x===0));
  const claim=json("ACTUAL_SOURCE_CLAIM.json").reported_snapshot;
  check("source_claim_issuance_binding",eq(claim,scope.current_source_claim)&&claim.taskId==="p196-r64-eighteenth-case-private38-carry-normalization-source"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===1&&claim.updatedAt===1798381019768&&claim.expiresAt===1798381919768);
  const auth=json("prior/ROOT_SOURCE_AUTHENTICATION.json");
  check("prior_genuine_source_only",prior.status==="PASS_UNCOMPILED"&&prior.candidate.commit==="cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4"&&prior.native_acceptance===false);
  check("prior_root_authentication_exact",auth.review_commit==="16ef8c685adee57d987e12c6ca0cbd46492b49f7"&&auth.review_binding.sha256===pin("prior/INDEPENDENT_SOURCE_REVIEW.json").sha256&&auth.readback_binding.sha256===pin("prior/SOURCE_REVIEW_READBACK.json").sha256);
  for(const ref of json("REFERENCE_BINDINGS.json").whole_saved_Git_inputs)check("reference_body_present:"+ref.role+":"+ref.git_blob_sha1,Object.keys(F).some(p=>same(pin(p),ref)));
  const failure=json("actual_failure/ORIGINAL_FAILURE_ASSESSMENT.json"),run=json("actual_failure/run.json"),log=read("actual_failure/COMPILE.log");
  check("actual_failed_source_audit_exact",read("actual_failure/Source.lean.txt")===old&&read("actual_failure/FullTypeAudit.lean.txt")===audit);
  check("actual_failed_compile_only",run.stages.length===1&&run.stages[0].returncode===1&&run.stages[0].seconds===72.920291684&&run.targets.length===0&&run.source_commit==="ca76df91ab373b27cfb9df17a0fd5221af7f7387");
  const errors=[...log.matchAll(/\.lean:(\d+):(\d+): error: omega could not prove the goal:/g)].map(m=>[Number(m[1]),Number(m[2])]);
  check("exact_five_reported_error_locations",eq(errors,[[1491,36],[1495,36],[1510,36],[1525,36],[1542,36]]));
  for(let i=0;i<errors.length;i++)check("error_corresponds_to_replaced_proof:"+errors[i][0],old.split("\n")[errors[i][0]-1]+"\n"===delta.operations[i].before);
  check("failure_decl38_not_public",failure.exact_source_location.declaration_index===38&&failure.exact_source_location.private_declaration==="grand_predecessor_nineteen_bound");
  check("failure_sorryAx_not_acceptance",failure.sorryAx_from_failed_elaboration===true&&log.includes("sorryAx")&&failure.native_acceptance===false&&failure.new_object===null);
  check("author_current454_exact_reproduction",M.authorReproduction.status==="PASS_EXACT_CURRENT_AUTHOR_REPRODUCTION"&&M.authorReproduction.check_count===454&&M.authorReproduction.whole_report_equal&&M.authorReproduction.executions===1&&same(pin("AUTHOR_DATA_CHECKS.json"),M.authorReproduction.report_pin));
  check("author454_report_saved_complete",json("AUTHOR_DATA_CHECKS.json").check_count===454&&json("AUTHOR_DATA_CHECKS.json").failed===0);
  check("author_readback_current_binding",M.authorReadback.candidate.commit===M.candidate.commit&&M.authorReadback.complete_file_count===35&&M.authorReadback.complete_bytes===823513&&M.authorReadback.native_acceptance===null);
  check("author_readback_parent",M.authorReadbackRaw.parents.length===1&&M.authorReadbackRaw.parents[0].sha===M.candidate.commit);
  check("author_actual_tree_matches_fresh_tree",eq(M.authorActualTree,M.packet));
  const failed=records.filter(r=>!r.pass);
  return {schema:1,status:failed.length?"FAIL":"PASS_BOUNDED_PRIVATE38_SOURCE_DATA",check_count:records.length,failed:failed.length,failed_records:failed,checks:records,execution:{Lean:0,controller:0,project_helpers:0,model:0,finite_domain_enumeration:0,original_provider:0,decoder:0,success_verifier:0,native:0,ref_mutation:0},compiled:false,native_acceptance:false};
}
