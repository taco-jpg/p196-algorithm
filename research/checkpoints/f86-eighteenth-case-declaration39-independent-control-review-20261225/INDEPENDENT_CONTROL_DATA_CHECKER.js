function verifyDeclaration39Controls(input,H) {
  const {files:F,rows:R,evidence:E}=input, checks=[], fingerprints={};
  const c=(name,pass,detail)=>{const r={name,pass:pass===true};if(detail!==undefined)r.detail=detail;checks.push(r);};
  const J=p=>JSON.parse(F[p]), eq=(a,b)=>H.canon(a)===H.canon(b), keys=o=>Object.keys(o).sort();
  const fp=p=>fingerprints[p]||(fingerprints[p]=H.fingerprint(F[p]));
  const pin=(p,x)=>{const a=fp(p);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===x[k]);};
  const rawpin=(s,x)=>{const a=H.fingerprint(s);return ["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===x[k]);};
  const count=(s,x)=>s.split(x).length-1;
  const by=Object.fromEntries(R.map(r=>[r.path,r]));
  const P=J("gate_pins.json"),Q=J("CONTROL_REVIEW_REQUIREMENTS.json"),S=J("FINAL_STATUS.json");
  const scope={accepted_inputs:59,native_stages:3,new_endpoints:1,new_modules:1};
  const limits={cpu_seconds:300,cpus:1,memory_bytes:8589934592,stack_bytes:67108864,wall_seconds:300};
  const candidate={commit:"fb7c9bccb84694fe23f7736259fc9195460e0c2b",root:"research/checkpoints/f86-eighteenth-case-declaration39-isolated-arithmetic-native-20261225",whole_tree:"18c2111fe4d372de97e9529f3634d99b4fbadab8",packet_tree:"518597a4a80ed0a47bfe65ce569d7af2ce5850fd"};
  c("exact_current_candidate",eq(E.candidate,candidate));
  c("actual_raw_commit_and_sole_parent",E.raw.sha===candidate.commit&&E.raw.tree.sha===candidate.whole_tree&&eq(E.raw.parents.map(p=>p.sha),["5280341e848292db29c281897211ae2743de188d"]));
  c("actual_parent_raw",E.parent_raw.sha===E.raw.parents[0].sha&&eq(E.parent_raw.parents.map(p=>p.sha),["50380db052723bd5f9d19dcd3d4de7f358ac0541"]));
  c("complete_actual_recursive_tree",E.packet.sha===candidate.packet_tree&&E.packet.truncated===false&&E.packet.tree.length===5992);
  const leaves=E.packet.tree.filter(r=>r.type==="blob"), rb=Object.fromEntries(leaves.map(r=>[r.path,r]));
  c("exact_5001_actual_leaf_domain",leaves.length===5001&&R.length===5001&&keys(by).length===5001&&eq(keys(rb),keys(by)));
  c("all_actual_modes_sizes_and_Git_identities",R.every(r=>r.mode==="100644"&&r.mode===rb[r.path].mode&&r.bytes===rb[r.path].size&&r.git_blob_sha1===rb[r.path].sha));
  c("packet_reconstructed_from_all_leaves",H.buildGitTree(R,H).sha===candidate.packet_tree);
  const spineNames=["research","checkpoints",candidate.root.split("/").at(-1)];
  for(let i=0;i<3;i++){
    const a=E.spines.current[i],b=E.spines.parent[i],name=spineNames[i];
    const select=t=>t.tree.filter(x=>x.path!==name).map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}));
    c("outside_packet_ancestor_"+i,a.truncated===false&&b.truncated===false&&eq(select(a),select(b)));
    c("authenticated_ancestor_trees_"+i,H.hashEntries(a.tree,H)===a.sha&&H.hashEntries(b.tree,H)===b.sha);
    c("ancestor_chain_"+i,i===0?(a.sha===E.raw.tree.sha&&b.sha===E.parent_raw.tree.sha):
      E.spines.current[i-1].tree.find(x=>x.path===spineNames[i-1]).sha===a.sha&&E.spines.parent[i-1].tree.find(x=>x.path===spineNames[i-1]).sha===b.sha);
  }
  c("current_and_parent_packet_spine",E.spines.current[2].tree.find(x=>x.path===spineNames[2]).sha===candidate.packet_tree&&E.spines.parent[2].tree.find(x=>x.path===spineNames[2]).sha==="0ffba44269d440b2cfaf26f24613d358153dbd1a");
  for(const p of keys(F)){
    const a=fp(p),r=by[p];
    c("whole_text:"+p,!!r&&a.bytes===r.bytes&&a.git_blob_sha1===r.git_blob_sha1&&a.mode===r.mode&&a.sha256===r.sha256&&(p==="gate_pins.json"||P.files[p]===a.sha256));
  }
  c("exact_5000_pins",keys(P.files).length===5000&&eq(keys(P.files),keys(by).filter(p=>p!=="gate_pins.json"))&&R.filter(r=>r.path!=="gate_pins.json").every(r=>P.files[r.path]===r.sha256));
  const immutable=Object.fromEntries(Object.entries(P.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
  c("exact_4999_immutable_map",keys(immutable).length===4999&&Q.immutable_approval_count===4999&&eq(Q.immutable_approval_excludes_only,["INDEPENDENT_CONTROL_REVIEW.json"]));
  c("exact_review_descriptor",eq(P.control_review,{file:"INDEPENDENT_CONTROL_REVIEW.json",sha256:P.files["INDEPENDENT_CONTROL_REVIEW.json"]}));
  c("exact_closure_descriptor",eq(P.closure,{file:"accepted_imports.json",sha256:P.files["accepted_imports.json"],expected_import_count:59}));
  c("exact_14_code_map",Q.code_files.length===14&&new Set(Q.code_files).size===14&&eq(Q.approved_code_sha256,Object.fromEntries(Q.code_files.map(p=>[p,P.files[p]]))));
  const B=J("DECL39_FILE_BINDINGS.json"),seal=J("DECL39_FINAL_MAP_SEAL.json");
  const excluded=["DECL39_FILE_BINDINGS.json","DECL39_FINAL_MAP_SEAL.json","gate_pins.json"];
  c("self_excluding_binding_domain",eq(B.excluded_self_seal_pins,excluded)&&B.rows.length===4998&&eq(B.rows.map(r=>r.path).sort(),keys(by).filter(p=>!excluded.includes(p))));
  c("all_binding_rows_match_actual_tree_and_pins",B.rows.every(r=>["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===by[r.path][k])));
  c("eight_final_map_seals",seal.check_count===8&&seal.checks.length===8&&seal.checks.every(x=>x.pass===true)&&seal.no_self_or_pins_cycle===true);
  c("final_map_counts_and_bindings",seal.file_count===5001&&seal.pin_count===5000&&seal.immutable_approval_count===4999&&seal.code_file_count===14&&pin("DECL39_FILE_BINDINGS.json",seal.file_bindings)&&pin("DECL39_PIN_PROJECTION.json",seal.pin_projection)&&pin("DECL39_DATA_CHECKS.json",seal.author_report));
  const preserve=J("DECL39_BASELINE_PRESERVATION.json"), aliases=preserve.preserved_aliases;
  function reconstructHistorical(commit,pinsPath,packet,n){
    const old=J(pinsPath),out=[],missing=[];
    for(const [path,sha] of Object.entries(old.files)){
      let r=by[path];
      if(!r||r.sha256!==sha){
        const a=aliases.find(a=>a.original_commit===commit&&a.original_path===path&&a.sha256===sha);
        r=a&&by[a.current_path];
        if(r&&["bytes","sha256","git_blob_sha1","mode"].some(k=>r[k]!==a[k]))r=null;
      }
      if(!r||r.sha256!==sha)missing.push(path);else out.push({...r,path});
    }
    out.push({...fp(pinsPath),path:"gate_pins.json"});
    c("all_historical_identities:"+commit,missing.length===0&&out.length===n&&H.buildGitTree(out,H).sha===packet,{files:n,missing});
    return {old,rows:out};
  }
  const oldState=reconstructHistorical("43105ab05b53cc6d8be06e4c9acf0310177386b3","history/diagnostic59_actual/gate_pins.json","bb9bc524eecab3a60199b7da4dc62335a0bed18e",4684);
  reconstructHistorical("50380db052723bd5f9d19dcd3d4de7f358ac0541","history/50380_projection_source_pair/gate_pins.json","0ffba44269d440b2cfaf26f24613d358153dbd1a",4961);
  c("all_declared_history_aliases_exact",aliases.every(a=>{const r=by[a.current_path];return !!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===a[k]);}));
  const oldPins=oldState.old,header=p=>Object.fromEntries(Object.entries(p).filter(([k])=>k!=="files"));
  const pp=J("DECL39_PIN_PROJECTION.json");
  c("whole_original_pins_binding",pin("history/diagnostic59_actual/gate_pins.json",pp.whole_original_pin_binding));
  c("pin_header_full_forward_inverse",eq(pp.before,header(oldPins))&&eq(pp.after,header(P)));
  c("pin_header_declared_changed_keys",eq(pp.changed_keys.slice().sort(),keys(pp.after).filter(k=>!eq(pp.after[k],pp.before[k])).sort()));
  c("accepted59_manifest_byte_identity",fp("accepted_imports.json").sha256===oldPins.files["accepted_imports.json"]&&fp("accepted_imports.json").sha256==="023fe192ecf6b2234291d5ab29f62b54fd2a3adfe8c8aecd6c357bf636a529fa");
  c("runtime_and_resource_helpers_unchanged",["runtime_manifest.json","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py"].every(p=>P.files[p]===oldPins.files[p])&&eq(P.runtime,oldPins.runtime)&&eq(P.limits,oldPins.limits));
  const m=J("accepted_imports.json"),G=J("EXACT_SOURCE_CLOSURE.json"),T=J("TARGETS.json").targets[0];
  c("exact_restore_only_accepted59",m.imports.length===59&&new Set(m.imports.map(x=>x.module)).size===59&&m.pending_roots.length===0&&m.old_source_compilations===0&&m.old_replays===0&&!m.imports.some(x=>x.module===T.module));
  c("accepted_graph_matches_each_provider",eq(G.accepted_graph,Object.fromEntries(m.imports.map(x=>[x.module,x.imports])))&&eq(G.target_graph,{[T.module]:T.source_imports}));
  const graph=G.graph,seen=new Set(),todo=[T.module];while(todo.length){const n=todo.pop();if(seen.has(n))continue;seen.add(n);for(const d of graph[n]||[])if(graph[d])todo.push(d);}
  const internal=Object.values(graph).flat().filter(n=>graph[n]).length,external=Object.values(graph).flat().filter(n=>!graph[n]);
  c("exact_reachable_60_97_5_cone",keys(graph).length===60&&seen.size===60&&internal===97&&external.length===5&&external.every(n=>n==="Std")&&G.total_nodes===60&&G.project_edges===97&&G.standard_edges===5);
  c("graph_is_exact_old_plus_target",eq(graph,{...G.accepted_graph,...G.target_graph})&&G.accepted_inputs===59&&G.new_modules===1&&G.endpoints===1&&G.native_stages===3);

  const code=F["run_gate.py"],oldCode=F["history/diagnostic59_actual/run_gate.py"],wf=F["WORKFLOW.yml"],oldWf=F["history/diagnostic59_actual/WORKFLOW.yml"];
  function fn(s,name){const tag="def "+name+"(",i=s.indexOf(tag),j=s.indexOf("\ndef ",i+tag.length);return i<0?null:s.slice(i,j<0?s.length:j);}
  function inverse(name,before,after,groups,n){
    c(name+"_exact_group_count",groups.length===n);
    let x=before;
    for(let i=0;i<groups.length;i++){const g=groups[i];c(name+"_forward_unique_"+(i+1),count(x,g.before)===1);x=x.replace(g.before,g.after);}
    c(name+"_complete_forward",x===after);
    x=after;
    for(let i=groups.length-1;i>=0;i--){const g=groups[i];c(name+"_inverse_unique_"+(i+1),count(x,g.after)===1);x=x.replace(g.after,g.before);}
    c(name+"_complete_inverse",x===before);
  }
  inverse("controller",oldCode,code,J("DECL39_CONTROLLER_DELTA.json").groups,12);
  inverse("workflow",oldWf,wf,J("DECL39_WORKFLOW_DELTA.json").groups,10);
  const config=J("DECL39_CONFIG_DELTA.json");
  c("twelve_exact_configuration_groups",config.groups.length===12);
  for(const g of config.groups){
    c("configuration_complete_pair:"+g.path,F[g.path]===g.after&&F["history/diagnostic59_actual/"+g.path]===g.before&&rawpin(g.before,g.before_pin)&&rawpin(g.after,g.after_pin));
  }
  for(const name of ["main","bind_restored","validate_diagnostic_stage_logs","validate_current_source_boundary","validate_diagnostic_instrumentation","validate_current_diagnostic_review","validate_reviewed_eighteenth58","validate_original_authority"]){
    c("unchanged_reviewed_function:"+name,fn(code,name)!==null&&fn(code,name)===fn(oldCode,name));
  }
  const ns="        def stage(target, stage_name, command, new_object=None):\n",ne='                                      "endpoint_axioms": axioms})\n            postcheck()\n';
  const unit=s=>s.slice(s.indexOf(ns),s.indexOf(ne,s.indexOf(ns))+ne.length);
  const u=unit(code),up=H.fingerprint(u);
  c("exact_native4030_unit",count(code,ns)===1&&count(code,ne)===1&&u===unit(oldCode)&&up.bytes===4030&&up.sha256==="1ec35ed309c5abdca0f9231803424c0b370e59ada88cb18b1d84064147d58ed3"&&eq(up,Q.current_native_unit));
  c("native_copies_current_selected_source",fn(code,"main").includes('shutil.copyfile(packet / target["source_file"], source)')&&fn(code,"main").includes('shutil.copyfile(packet / target["audit_file"], audit)')&&fn(code,"main").includes('frozen[str(source)], frozen[str(audit)] = target["source_sha256"], target["audit_sha256"]'));
  const authority=fn(code,"validate_decl39_repair_authority");
  c("current_false_null_false_guard",authority.includes('review["native_acceptance"] is False and review["new_object"] is None')&&authority.includes('review["control_approval"] is False'));
  c("current_LF_boundary_guard",authority.includes('(b"\\n"+raw,actual[version])')&&authority.includes('for version, text in (("before",original_diagnostic),("after",source_text))')&&authority.includes('len(bindings["declaration_span_bindings"]) == len(declaration_rows) == 49'));
  c("historical_validation_uses_archived_context",authority.includes('historical = packet / "history/diagnostic59_actual"')&&authority.includes('return validate_diagnostic_instrumentation(historical, historical_pins, historical_pins["files"],')&&authority.includes('historical_targets[0], original_diagnostic, audit_text)'));
  c("historical_CODE_domain_remains_baseline",fn(code,"validate_reviewed_eighteenth58").includes('prior_review["approved_code_sha256"] == {n:prior_pins["files"][n] for n in baseline.CODE}'));
  c("current_preflight_selects_current_repair",fn(code,"preflight").includes("validate_decl39_repair_authority(packet, pins, files, target, source_text, audit_text)")&&fn(code,"preflight").includes('review.get("approved_immutable_input_sha256") == immutable'));
  const D=J("CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json"),V=J("diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"),C=J("diagnostic_source_review/INDEPENDENT_BINDINGS.json"),RA=J("diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"),SR=J("declaration39_source_review_readback/SOURCE_READBACK.json");
  c("current_cbc0_source_16ef_review_8eb_root",D.candidate.commit==="cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4"&&D.review_commit==="16ef8c685adee57d987e12c6ca0cbd46492b49f7"&&D.Root_authentication_commit==="8eb96edd6b50ee80cc378a78526a06c473408979"&&eq(V.candidate,D.candidate)&&eq(C.candidate,D.candidate)&&eq(RA.candidate,D.candidate));
  c("current_whole_receipt_bindings",pin("diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json",D.review_main)&&pin("diagnostic_source_review/INDEPENDENT_BINDINGS.json",D.review_bindings)&&pin("diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json",D.Root_authentication_main)&&pin("declaration39_source_review_readback/SOURCE_READBACK.json",D.review_readback.main));
  c("current_source_descriptor_and_target",eq(V.source,D.source)&&eq(V.audit,D.audit)&&T.source_file==="repair_source/"+D.source.file&&T.audit_file==="repair_source/"+D.audit.file&&pin(T.source_file,D.source)&&pin(T.audit_file,D.audit));
  c("current_exact_108056_13914_pins",T.source_bytes===108056&&T.audit_bytes===13914&&T.source_sha256==="4f01afbbb49088c0fa40beec8dce2210f2bb2ce03767446dc199e3d0a7eb914a"&&T.audit_sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
  c("current_authority_graft_counts",eq(Object.fromEntries(D.grafts.map(g=>[g.prefix,g.file_count])),{repair_source:94,diagnostic_source_review:112,diagnostic_root_authentication:1}));
  for(const g of D.grafts){
    const actual=R.filter(r=>r.path.startsWith(g.prefix+"/")).map(r=>({...r,path:r.path.slice(g.prefix.length+1)}));
    c("complete_graft:"+g.prefix,actual.length===g.file_count&&g.rows.length===g.file_count&&eq(actual.map(r=>r.path).sort(),g.rows.map(r=>r.path).sort())&&g.rows.every(r=>["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===by[g.prefix+"/"+r.path][k])));
    if(g.packet_tree)c("graft_tree:"+g.prefix,H.buildGitTree(actual,H).sha===g.packet_tree);
  }
  const sourceRows=Object.fromEntries(D.grafts.find(g=>g.prefix==="repair_source").rows.map(r=>[r.path,r]));
  c("companion_complete94_coverage",C.current_complete_coverage.length===94&&C.current_actual_rows.length===94&&C.current_complete_coverage.every(r=>sourceRows[r.path]&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===sourceRows[r.path][k]))&&C.current_actual_rows.every(r=>sourceRows[r.path]&&["bytes","git_blob_sha1","mode"].every(k=>r[k]===sourceRows[r.path][k])));
  const reviewRows=SR.review_own_complete_reads.concat(SR.review_aliases),reviewBy=Object.fromEntries(D.grafts.find(g=>g.prefix==="diagnostic_source_review").rows.map(r=>[r.path,r]));
  c("genuine_source_readback_all112",SR.status==="PASS_COMPLETE_GENUINE_DECLARATION39_SOURCE_REVIEW_READBACK"&&SR.review.commit===D.review_commit&&eq(SR.review.main,D.review_main)&&reviewRows.length===112&&new Set(reviewRows.map(r=>r.path)).size===112&&reviewRows.every(r=>reviewBy[r.path]&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===reviewBy[r.path][k])));
  const src=F[T.source_file],audit=F[T.audit_file],ep=J("ENDPOINTS.json").endpoints[0],short=T.endpoints[0].split(".").at(-1),mark="theorem "+short;
  const st=src.split(mark)[1].split(" := by")[0],at=audit.split("\nexample")[1].split(" :=")[0];
  c("unique_complete_source_and_literal_audit",count(src,mark)===1&&count(audit,"\nexample\n")===1);
  c("source_and_audit_full_literal_types",V.complete_source_type===st&&V.full_type===st&&V.complete_literal_audit_type===at&&V.full_literal_type===at&&ep.literal_type===st&&ep.audit_literal_type===at);
  c("entire_public_telescope_and_original_17_14_five",V.public_telescope===ep.public_telescope&&st.startsWith(V.public_telescope)&&at.startsWith(V.public_telescope)&&eq([V.original_binders,V.original_premises,V.original_conclusion_implications,V.conclusion_implications],[17,14,5,5])&&eq([ep.explicit_arguments,ep.proof_premises,ep.conclusion_implications],[17,14,5])&&eq(V.additional_public_premises,[])&&eq(V.new_public_premises,[]));
  c("current_scope_no_strengthened_premise",eq(V.scope,{accepted_inputs:59,pending_inputs:0,new_modules:1,endpoints:1,total_nodes:60,project_edges:97,standard_edges:5})&&eq(V.exact_source_scope,{new_modules:1,endpoints:1})&&V.module===T.module&&V.endpoint===T.endpoints[0]);
  c("source_only_current_flags",V.schema===1&&V.status==="PASS_UNCOMPILED"&&V.private_proof_changed===true&&V.instrumentation_unchanged===true&&V.public_proof_changed===false&&V.instrumentation_only===false&&V.compiled===false&&V.native_acceptance===false&&V.new_object===null&&V.control_approval===false&&V.performance_measured===false&&V.resource_changes===false);
  c("exact49_48_50_declaration_contract",eq(V.declarations,{total:49,headers_unchanged:49,other_bodies_unchanged:48,changed_private_declaration:"future_eighteen_eighteen_scalar",changed_declaration_index:39,new_declarations:0,physical_markers_unchanged:50}));
  const delta=J("repair_source/SOURCE_DELTA.json"),op=delta.operations[0],oldSrc=F["history/diagnostic59_actual/diagnostic_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt"];
  c("one_private_body_complete_forward_inverse",delta.operations.length===1&&count(src,op.after)===1&&count(oldSrc,op.before)===1&&src.replace(op.after,op.before)===oldSrc&&oldSrc.replace(op.before,op.after)===src&&rawpin(op.before,op.before_pin)&&rawpin(op.after,op.after_pin));
  c("same_private_header_full_public_suffix",op.before.split(":= by")[0]===op.after.split(":= by")[0]&&src.slice(src.indexOf(mark))===oldSrc.slice(oldSrc.indexOf(mark))&&V.entire_public_suffix_unchanged===true&&V.public_statement_unchanged===true);
  c("original_diagnostic_full_source_recovered",H.fingerprint(oldSrc).bytes===107372&&H.fingerprint(oldSrc).sha256==="83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7");
  const markers=J("repair_source/PHYSICAL_MARKERS.json").markers,decls=J("repair_source/DECLARATION_BINDINGS.json").declarations;
  c("all50_physical_markers_exact",markers.length===50&&markers.every(m=>count(src,m.text)===1&&count(oldSrc,m.text)===1)&&count(src,"#eval do\n")===50&&count(src,'IO.FS.Handle.mk "/dev/stdout" .append')===50&&count(src,"  h.flush\n")===50);
  for(let i=0;i<49;i++){
    const a=C.declaration_span_bindings[i],d=decls[i],left=markers[i].text,right=markers[i+1].text;
    c("declaration_name_and_change:"+String(i+1),a.index===d.index&&d.index===i+1&&a.name===d.name&&d.name===markers[i].name&&a.same===(i!==38)&&d.body_changed===(i===38));
    for(const [version,text] of [["before",oldSrc],["after",src]]){
      const start=text.indexOf(left)+left.length,end=text.indexOf(right),body=text.slice(start,end);
      c("exact_author_and_reviewer_span:"+String(i+1)+":"+version,start<=end&&rawpin(body,d[version])&&rawpin("\n"+body,a[version]));
    }
  }
  c("bound_previous_source_DATA_without_rerun",V.static_verification.check_count===253&&V.static_verification.failed===0&&V.static_verification.author_current_check_count===516&&V.static_verification.historical_suites_rerun===0&&eq(C.author_report,V.static_verification.author_exact_report)&&eq(C.independent_report,V.static_verification.report)&&P.files["repair_source/AUTHOR_DATA_CHECKS.json"]===V.static_verification.author_exact_report.sha256&&P.files["diagnostic_source_review/INDEPENDENT_DATA_CHECKS.json"]===V.static_verification.report.sha256);
  c("Root32_authentication_actual_schema",RA.schema===1&&RA.status==="PASS_ROOT_AUTHENTICATION_OF_GENUINE_DECLARATION39_SOURCE_REVIEW"&&RA.check_count===32&&eq(RA.failed,[])&&RA.review_commit===D.review_commit&&eq(RA.review_binding,D.review_main)&&RA.readback_commit===D.review_readback.commit&&eq(RA.source,V.source)&&eq(RA.audit,V.audit)&&RA.all_declaration_headers_unchanged===49&&RA.other_declaration_bodies_unchanged===48&&RA.compiled===false&&RA.native_acceptance===false&&RA.control_approval===false&&RA.performance_measured===false);
  c("Root_source_logging_and_limits_exact",eq(RA.logging_requirements,V.logging_requirements)&&eq(RA.logging_requirements,J("repair_source/LOGGING_REQUIREMENTS.json"))&&eq(RA.resources,V.resources)&&eq(RA.resources,limits));

  const proj=J("CURRENT_PROJECTION_CONTRACT.json"),oc=J("CURRENT_ORIGINAL_INPUT_CONTRACT.json");
  const targetLines=wf.split("\n").filter(l=>l.trimStart().startsWith("text_targets="));
  c("one_literal_export_projection_map",targetLines.length===1);
  const projected=JSON.parse(targetLines[0].trim().slice("text_targets=".length).replace(/'/g,'"').replace(/\bNone\b/g,"null"));
  c("exact_nine_unchanged_projection_paths",eq(keys(projected),proj.expected_paths.slice().sort())&&proj.expected_paths.length===9&&eq(proj.expected_paths.slice().sort(),J("history/diagnostic59_actual/CURRENT_PROJECTION_CONTRACT.json").expected_paths.slice().sort()));
  c("export_source_matches_actual_current_target",eq(projected[proj.source.path],{bytes:T.source_bytes,sha256:T.source_sha256})&&proj.source.bytes===T.source_bytes&&proj.source.sha256===T.source_sha256);
  c("export_audit_matches_complete_literal",eq(projected[proj.audit.path],{bytes:T.audit_bytes,sha256:T.audit_sha256})&&proj.audit.bytes===T.audit_bytes&&proj.audit.sha256===T.audit_sha256);
  c("seven_other_projection_paths_remain_runtime_bound",keys(projected).filter(p=>p!==proj.source.path&&p!==proj.audit.path).every(p=>projected[p]===null));
  c("unchanged_projection_bounds_and_decoder",proj.raw_total_bound===16777216&&proj.compressed_total_bound===4194304&&proj.chunk_bytes===24576&&proj.previous_decoder_algorithm_reused===true&&proj.original_archive_unmodified===true&&proj.projection_after_sealed_original_zip===true&&proj.projection_failure_preserves_artifact===true);
  c("no_invented_future_original_fields",proj.head===null&&proj.job_id===null&&proj.run_id===null&&proj.object.bytes===null&&proj.object.sha256===null&&oc.new_route.actual_head===null&&oc.new_route.actual_run===null&&oc.new_route.actual_object===null&&oc.new_route.actual_admission===null);
  c("unchanged_reviewed_success_verifier23223",oc.original_data_verifier.verifier_bytes===23223&&oc.original_data_verifier.verifier_sha256==="beae7f50665f736b5616caa95c09faa2e4a71a5b4ddc6759f332ddb7d4827bc8"&&oc.original_data_verifier.independent_code_review==="45114ee10b030d3634b135fb09320484c1f517fe"&&oc.original_data_verifier.readback==="cb7fe9c7521666385f93a0678b99cafd4073d810"&&oc.original_data_verifier.verifier_or_decoder_execution_by_gate_author===0&&oc.original_data_verifier.actual_bindings===null);
  c("same_receipt_and_source_review_interface",oc.new_route.receipt_schema==="p196-r64-eighteenth-case-declaration-progress-native-v1-receipt"&&code.includes("SCHEMA = 'p196-r64-eighteenth-case-declaration-progress-native-v1'")&&code.includes('packet / "diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"'));
  c("complete50_ordered_success_markers",eq(oc.diagnostic_success_log_contract.compile_markers,D.expected_compile_marker_lines)&&oc.diagnostic_success_log_contract.compile_markers.length===50&&oc.diagnostic_success_log_contract.replay_remainder===""&&oc.diagnostic_success_log_contract.raw_log_bytes_unchanged===true);
  const resourceLine='P196_CASE59_NATIVE_LIMITS {"observed_child_limits":{"cpu_seconds":[300,300],"cpus":1,"memory_bytes":[8589934592,8589934592],"stack_bytes":[67108864,67108864]},"parent_wall_timeout_seconds":300,"schema":"p196-case59-declaration-progress-child-limits-v1"}\n';
  c("exact_physical300_resource_line",oc.diagnostic_success_log_contract.exact_resource_line===resourceLine&&eq(P.limits,limits)&&eq(Q.limits,limits)&&eq(oc.limits,limits));
  const claim=J("ACTUAL_NATIVE_CLAIM.json").task,am=J("FENCE2_AUTHORITY_AMENDMENT.json");
  const expectedClaim={taskId:"p196-r64-eighteenth-case-declaration39-isolated-arithmetic-native-59-1-1",agentNumber:64,owner:"bowen",fence:2,expiresAt:1798379673133,status:"active",resultEventId:null,updatedAt:1798378773133};
  c("actual_root64_fence2_issuance",eq(claim,expectedClaim)&&eq(Q.current_claim,claim)&&eq(S.task,claim)&&eq(oc.new_route.task,claim)&&eq(am.task,claim));
  c("strict_fence2_in_controller_and_pins",count(code,"NATIVE_FENCE = 2")===1&&!code.includes("NATIVE_FENCE = 1")&&P.native_task_fence===2&&fn(code,"preflight").includes('claim["fence"] == NATIVE_FENCE')&&fn(code,"preflight").includes('pins["native_task_fence"] == NATIVE_FENCE'));
  c("fence1_history_and_exact_one_literal_amendment",am.historical_fence1_issuance.fence===1&&am.no_native_during_lapse===true&&am.same_task_owner===true&&F["history/fence1_projection_preparation/run_gate.py"].replace("NATIVE_FENCE = 1","NATIVE_FENCE = 2")===code&&pin("run_gate.py",am.current_controller));
  const wc=J("WORKFLOW_SOURCE_PAIR_CORRECTION.json"),wg=wc.groups[0];
  c("preserved_exact_stale_source_pair_correction",wc.groups.length===1&&F["history/50380_projection_source_pair/WORKFLOW.yml"].replace(wg.before,wg.after)===wf&&pin("history/50380_projection_source_pair/WORKFLOW.yml",wc.before_workflow)&&pin("WORKFLOW.yml",wc.after_workflow)&&wc.actual_activation===false&&wc.compact_algorithm_nine_paths_unchanged===true);
  const correction=J("DECL39_SCHEMA_CORRECTION.json");
  c("two_prior_selector_findings_preserved",F["DECL39_SCHEMA_CORRECTION.json"].includes("native_acceptance")&&F["DECL39_SCHEMA_CORRECTION.json"].includes("declaration")&&F["DECL39_SCHEMA_CORRECTION.json"].includes("c20187"));
  const baseline=J("DECL39_BASELINE_REVIEW_BINDING.json"),prior=J("prior/diagnostic59_genuine_control_review/INDEPENDENT_CONTROL_REVIEW.json");
  c("genuine_reviewed_baseline_and_readback_whole",baseline.review_commit==="9228cc6e24fd25dd7ba9f8a681d32afaac029390"&&baseline.readback_commit==="cdfa8fe55199777e444f1bdbf2d40dfb46ab1865"&&pin(baseline.main.file,baseline.main)&&pin(baseline.readback.file,baseline.readback)&&prior.candidate.commit==="43105ab05b53cc6d8be06e4c9acf0310177386b3");
  c("prior_scope_limits_and_complete_immutable_map",eq(prior.approved_scope,scope)&&eq(prior.approved_limits,limits)&&eq(prior.approved_immutable_input_sha256,Object.fromEntries(Object.entries(oldPins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"))));
  c("prior13_code_map_and_added_archived_controller_only",keys(prior.approved_code_sha256).length===13&&eq(keys(Q.approved_code_sha256),keys({...prior.approved_code_sha256,"history/diagnostic59_actual/run_gate.py":oldPins.files["run_gate.py"]}))&&Q.approved_code_sha256["history/diagnostic59_actual/run_gate.py"]===oldPins.files["run_gate.py"]);
  const history=J("DECL39_FAILURE_HISTORY.json");
  c("actual_old_failure_not_reclassified",history.custody==="98a98516fe736ce8e79e40d6d5b05c01b4251f7c"&&history.head==="3efac5a7ebb9542ead0e87fa76a442df3d0dd244"&&history.run===52106846824&&history.job===161120505044&&history.returncode===124&&history.timeout===true&&history.object===null&&history.acceptance===null&&history.audit===null&&history.replay===null&&history.internal_tactic_hotspot===null&&history.marker40_present===false);
  c("no_original_reacquisition_or_historical_suite",history.full_originals_reacquired===false&&history.original_log_slot==="CLOSED"&&history.artifact_slot==="UNREQUESTED"&&history.historical_suites_rerun===false&&Q.historical_suites_rerun===false);
  c("disabled_exact59_1_1_3_current_gate",P.enabled===false&&S.enabled===false&&eq(P.new_scope,scope)&&eq(Q.approved_scope,scope)&&eq(S.scope,scope)&&S.current_independent_controls===null&&S.native_acceptance===null&&S.actual_head===null&&S.actual_run===null&&S.actual_object===null);
  c("exact_owned_route",P.proposed_branch==="research/f86-eighteenth-case-declaration39-isolated-arithmetic-native-20261225"&&P.proposed_workflow===".github/workflows/research-f86-eighteenth-case-declaration39-isolated-arithmetic-native-20261225.yml"&&oc.new_route.packet_root===candidate.root&&wf.includes("branches: ["+P.proposed_branch+"]")&&code.includes('BRANCH = "'+P.proposed_branch+'"'));
  c("genuine_current_approval_and_live_root_still_required",eq(P.activation_blockers,["GENUINE_CURRENT_DECLARATION39_CONTROL_REVIEW_REQUIRED","ROOT_LIVE_AUTHORITY_AND_UNUSED_ROUTE_CHECK_REQUIRED","ROOT_FINALIZATION_AND_ACTIVATION_ONLY"])&&Q.claim_is_snapshot_root_live_check_required===true&&Q.current_target_native_approval===false);
  c("exact_required_control_status_and_fields",Q.required_status==="PASS_EIGHTEENTH_CASE_DECLARATION39_ISOLATED_ARITHMETIC59_SOURCE_CONTROL_REVIEW_INACTIVE"&&Q.required_review_fields.every(k=>["schema","status","approved_scope","approved_limits","approved_code_sha256","approved_immutable_input_sha256","approved_workflow_sha256","approved_input_handoff_sha256"].includes(k))&&Q.required_review_fields.length===8&&Q.controller_inverse_groups===12&&Q.workflow_inverse_groups===10&&Q.config_inverse_groups===12);
  c("author_current733_reproduced_whole_report",E.author_reproduced.check_count===733&&E.author_reproduced.failed.length===0&&E.author_reproduced.checks.length===733&&E.author_reproduced.checks.every(r=>r.pass===true)&&H.canon(E.author_reproduced)+"\n"===F["DECL39_DATA_CHECKS.json"]&&fp("DECL39_DATA_CHECKS.json").sha256==="3ba2919019d7a4f1f80802abfb8b80124b6eb2c0d5c2244783b622c8e7cf5df4");
  c("ordered70_current_author_recipe",J("DECL39_DATA_INPUT_RECIPE.json").paths.length===70&&new Set(J("DECL39_DATA_INPUT_RECIPE.json").paths).size===70&&J("DECL39_DATA_INPUT_RECIPE.json").paths.every(p=>typeof F[p]==="string"));
  const ar=JSON.parse(E.author_readback_text),ah=JSON.parse(E.author_handoff_text);
  c("whole_final_author_readback",H.fingerprint(E.author_readback_text).sha256==="76e2de8e74921ab08d90c5418eef3e8479cac21bb0e10a54b986683c7582e053"&&ar.status==="PASS_COMPLETE_CURRENT_DECLARATION39_FENCE2_PROJECTION_GATE_READBACK"&&eq(ar.candidate,candidate)&&eq(ah.candidate,candidate));
  c("actual_author_readback_commit_parent",E.author_readback_raw.sha==="62972ea3e1bfddd53be70871840507c658a3a1b3"&&eq(E.author_readback_raw.parents.map(x=>x.sha),[candidate.commit]));
  c("author_readback_exact_current_maps",eq(ar.counts,{code_files:14,files:5001,immutable_approvals:4999,pins:5000,raw_tree_entries:5992})&&ar.exact_delta.added.length===40&&ar.exact_delta.modified.length===20&&ar.exact_delta.removed.length===0&&eq(ar.final_map_seals,seal));
  c("author_readback_whole_current_text_bindings",ar.whole_current_texts.length===41&&ar.whole_current_texts.every(r=>by[r.path]&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===by[r.path][k])));
  c("author_handoff_current_code_pins_source_and_claim",pin("run_gate.py",ah.controller)&&pin("WORKFLOW.yml",ah.workflow)&&pin("gate_pins.json",ah.gate_pins)&&pin("CONTROL_REVIEW_REQUIREMENTS.json",ah.control_requirements)&&eq(ah.claim,claim)&&ah.source_pair.bytes===T.source_bytes&&ah.source_pair.sha256===T.source_sha256);
  const failed=checks.filter(x=>!x.pass);
  return {schema:1,status:failed.length?"FAIL_CURRENT_DECLARATION39_CONTROL_DATA":"PASS_CURRENT_DECLARATION39_CONTROL_DATA",candidate,check_count:checks.length,failed,checks,execution:{pure_DATA_only:true,current_author_report_reproduced_before_this_checker:true,historical_suites_rerun:0,controllers:0,project_helpers:0,Lean:0,native:0,models:0,decoder:0,original_success_verifier:0,original_requests:0,ref_mutations:0}};
}

