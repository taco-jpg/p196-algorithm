function verifyMiddleSixContinuation(files,H) {
  const out=[];
  const C=(id,pass,details=null)=>out.push({id,pass:!!pass,details});
  const J=p=>JSON.parse(files[p]);
  const fp=s=>H.fingerprint(s), eq=(a,b)=>H.canon(a)===H.canon(b);
  const recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
  for(const row of recipe.rows){
    C("whole_input_present_"+row.path,typeof files[row.path]==="string");
    if(typeof files[row.path]!=="string")continue;
    const p=fp(files[row.path]);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])C("whole_input_"+k+"_"+row.path,p[k]===row[k]);
  }
  const K=J("EXACT_ENDPOINT_CONTRACT.json"),S=files[K.source.file],A=files[K.audit.file];
  const scope=J("SOURCE_SCOPE.json"),comp=J("SOURCE_COMPOSITION.json");
  const parent=J("parent/candidate/EXACT_ENDPOINT_CONTRACT.json");
  const pr=J("parent/INDEPENDENT_SOURCE_REVIEW.json");
  const ps=files["parent/candidate/"+parent.source.file],pa=files["parent/candidate/"+parent.audit.file];
  for(const [tag,body,pin] of [["current_source",S,K.source],["current_audit",A,K.audit],["parent_source",ps,parent.source],["parent_audit",pa,parent.audit]]){
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])C(tag+"_"+k,fp(body)[k]===pin[k]);
  }
  C("source_import",S.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+parent.module);
  C("audit_import",A.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import "+K.module);
  C("genuine_parent_status",pr.status==="PASS_UNCOMPILED");
  C("genuine_parent_candidate",pr.candidate.commit==="db6e4467fc313230eab2f78f0a9ac14e44dce26e");
  C("genuine_parent_source",pr.source.sha256===parent.source.sha256);
  C("genuine_parent_audit",pr.audit.sha256===parent.audit.sha256);
  C("source_telescope_exact",K.public_telescope===parent.public_telescope);
  C("literal_type_original_prefix",K.complete_literal_audit_type.startsWith(comp.type_prefix));
  C("source_type_original_prefix",K.complete_source_type.startsWith(comp.type_prefix));
  C("parent_source_type_exact",K.prior_complete_source_type===parent.complete_source_type);
  C("parent_literal_type_exact",K.prior_complete_literal_audit_type===parent.complete_literal_audit_type);
  C("whole_parent_source_conclusion",K.complete_source_type===comp.type_prefix+"(\n    "+comp.whole_parent_conclusion+") ∧\n    "+comp.new_appendix);
  C("whole_parent_literal_conclusion",K.complete_literal_audit_type===comp.type_prefix+"(\n    "+comp.whole_parent_literal_conclusion+") ∧\n    "+comp.new_literal_appendix);
  C("parent_source_conclusion_projection",parent.complete_source_type===comp.type_prefix+comp.whole_parent_conclusion);
  C("parent_literal_conclusion_projection",parent.complete_literal_audit_type===comp.type_prefix+comp.whole_parent_literal_conclusion);
  C("current_contract_appendix",K.new_appendix===comp.new_appendix&&K.new_literal_appendix===comp.new_literal_appendix);
  const th="theorem "+K.endpoint_short,sp=S.indexOf(th),se=S.indexOf(" := by",sp);
  const ap=A.indexOf("\nexample")+8,ae=A.indexOf(" := by",ap);
  C("actual_complete_source_type",sp>=0&&S.slice(sp+th.length,se)===K.complete_source_type);
  C("actual_complete_literal_type",ap>=8&&A.slice(ap,ae)===K.complete_literal_audit_type);
  C("actual_public_proof",S.slice(se+7,S.indexOf("\n\n#print axioms",se))===comp.public_proof);
  C("source_print_axioms",S.includes("#print axioms "+K.endpoint_short));
  C("audit_print_axioms",A.includes("#print axioms "+K.endpoint));
  C("audit_exact_application",A.includes("exact "+K.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
  C("public_omega_zero",!/\bomega\b/.test(comp.public_proof));
  C("no_unsafe_source",!/\b(?:sorry|admit|axiom|unsafe|native_decide|decide_cbv)\b/.test(S.replace(/#print axioms[^\n]*/g,"")));
  const binderGroups=[];let depth=0,start=-1;
  for(let i=0;i<K.public_telescope.length;i++){const c=K.public_telescope[i];if(c==="("){if(depth===0)start=i;depth++;}else if(c===")"){depth--;if(depth===0)binderGroups.push(K.public_telescope.slice(start,i+1));}}
  C("balanced_telescope",depth===0);
  C("seventeen_binders",binderGroups.length===17);
  C("three_original_data_binders",binderGroups.filter(x=>/^\((?:t|d|L) :/.test(x)).length===3);
  C("fourteen_original_premises",binderGroups.filter(x=>!(/^\((?:t|d|L) :/.test(x))).length===14);
  C("five_original_implications",(comp.type_prefix.slice(K.public_telescope.length).match(/→/g)||[]).length===5);
  C("no_new_premises",K.additional_public_premises===0&&eq(K.new_public_premises,[])&&scope.additional_public_premises===0);
  const cp=J("CURRENT_COPY_BINDINGS.json");
  C("seven_exact_copies",cp.count===7&&cp.copies.length===7);
  for(const r of cp.copies){
    C("copy_current_"+r.name,S.slice(r.current.char_start,r.current.char_end)===r.body);
    C("copy_parent_"+r.name,ps.slice(r.prior_binding.current.char_start,r.prior_binding.current.char_end)===r.body);
    C("copy_sha_"+r.name,fp(r.body).sha256===r.sha256&&r.sha256===r.prior_binding.sha256);
    C("copy_bytes_"+r.name,fp(r.body).bytes===r.bytes);
    C("copy_current_byte_range_"+r.name,H.utf8(S.slice(0,r.current.char_start)).length===r.current.byte_start&&H.utf8(S.slice(0,r.current.char_end)).length===r.current.byte_end);
    C("copy_private_"+r.name,r.body.startsWith("private theorem "+r.name));
  }
  const np=J("NEW_LEMMA_BINDINGS.json");
  C("seven_new_private_arguments",np.count===7&&np.lemmas.length===7);
  for(const r of np.lemmas){
    C("new_body_"+r.name,S.slice(r.current.char_start,r.current.char_end)===r.body);
    C("new_hash_"+r.name,fp(r.body).sha256===r.sha256);
    C("new_header_"+r.name,r.body.startsWith(r.header+":="));
    C("new_unique_"+r.name,S.indexOf(r.body)===S.lastIndexOf(r.body));
    C("new_private_"+r.name,r.body.startsWith("private theorem "+r.name));
  }
  const rd=np.rows_definition;
  C("current_four_row_definition",S.slice(rd.current.char_start,rd.current.char_end)===rd.body);
  C("current_four_rows",eq(K.rows,[[7,15,10,1,1,0,0],[8,16,12,6,0,0,1],[8,17,14,10,1,0,1],[9,18,17,15,0,1,0]]));
  C("four_row_audit_expansion",K.complete_literal_audit_type.includes(comp.expanded_current_rows));
  const api=J("CURRENT_API_BINDINGS.json");
  C("thirteen_primary_interfaces",api.count===13&&api.headers.length===13);
  for(const r of api.headers){
    const b=files[r.provider_file];
    C("API_full_provider_"+r.name,typeof b==="string"&&fp(b).sha256===r.provider_identity.sha256);
    C("API_exact_header_"+r.name,typeof b==="string"&&b.slice(r.provider_char_start,r.provider_char_start+r.header.length)===r.header);
    C("API_header_hash_"+r.name,fp(r.header).sha256===r.header_identity.sha256);
  }
  const proofRequirements={
    width:"have hL23 : 23 ≤ L :=",
    parent_next:"hSelected.2.2.2.1 hU20 hQ20",
    actual_future:"actual_growing_data t d L hcan hcU hcT hcR hg h0 h1 h2 hpal",
    same_q:"future_twelve_twenty_two (Q (columnSum d L) L) L hQad hB hL23 hg h0 h1 hsmall",
    same_U:"after_three_seven_fifteen (columnSum d L) L hUad hTad hRad hL23",
    low_cuts:"hRows, hUl22, hTl22, hRl22, hB22, hC22, hBh23, hCh23"
  };
  for(const [k,v]of Object.entries(proofRequirements))C("public_join_"+k,comp.public_proof.includes(v));
  for(const [k,v]of Object.entries({B_alias:"change carry B (L + 1) = 0 at hB0",C_alias:"change carry C (L + 1) = 0 at hC0",B_low22:"change carry B 22 = 1 at bl22",C_low22:"change carry C 22 = 1 at cl22",B_high22:"change carry B ((L + 1) - 22) = 0 at bh22",C_high22:"change carry C ((L + 1) - 22) = 0 at ch22"}))C("explicit_alias_"+k,S.includes(v));
  const graph=J("EXACT_SOURCE_CLOSURE.json"),gr=graph.graph,map=new Map(gr),seen=new Set(),visiting=new Set(),order=[];
  let cycle=false,missing=false;
  function dfs(n){if(n==="Std")return;if(visiting.has(n)){cycle=true;return;}if(seen.has(n))return;if(!map.has(n)){missing=true;return;}visiting.add(n);for(const x of map.get(n))dfs(x);visiting.delete(n);seen.add(n);order.push(n);}
  dfs(K.module);
  C("source_graph_acyclic",!cycle);C("source_graph_closed",!missing);
  C("sixty_five_reachable",seen.size===65&&gr.length===65&&graph.total_nodes===65&&graph.minimal_reachable_nodes===65);
  C("project_edges_102",gr.reduce((n,[_m,es])=>n+es.filter(e=>e!=="Std").length,0)===102&&graph.project_edges===102);
  C("standard_edges_5",gr.reduce((n,[_m,es])=>n+es.filter(e=>e==="Std").length,0)===5&&graph.standard_edges===5);
  C("topological_order",eq(order,graph.topological_order));
  C("accepted59_pending5_target1",graph.accepted_inputs===59&&graph.pending_dependencies===5&&graph.pending.length===5&&graph.new_modules===1);
  C("target_import_parent",eq(map.get(K.module),[parent.module]));
  const gb=J("PARENT_GRAFT_BINDINGS.json");
  C("exact_parent_tree_from_all_rows",H.buildGitTree(gb.rows.map(x=>({...x,path:x.path.slice(7)})),H).sha===gb.graft.tree);
  C("parent_complete_410_rows",gb.rows.length===410);
  const expected=new Map([...gb.rows,...J("REFERENCE_BINDINGS.json").rows].map(x=>[x.path,x]));
  expected.set(K.source.file,K.source);expected.set(K.audit.file,K.audit);
  for(const r of [graph.target,...graph.pending]){
    for(const k of ["source","audit"]){const p=r[k],row=expected.get(p.file);C("closure_"+k+"_"+r.module,!!row&&row.sha256===p.sha256&&row.git_blob_sha1===p.git_blob_sha1&&row.bytes===p.bytes);}
  }
  for(const r of gb.rows)C("graft_identity_"+r.path,r.mode==="100644"&&Number.isInteger(r.bytes)&&/^[a-f0-9]{40}$/.test(r.git_blob_sha1)&&/^[a-f0-9]{64}$/.test(r.sha256));
  const cc=graph.current_case_selection,cr=J("current_case/INDEPENDENT_SOURCE_REVIEW.json"),ca=J("current_case/ROOT_SOURCE_AUTHENTICATION.json");
  C("current_case_exact_source",fp(files[cc.current_source.file]).sha256==="a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7");
  C("current_case_exact_audit",fp(files[cc.current_audit.file]).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
  C("current_case_genuine_review",cr.status==="PASS_UNCOMPILED"&&cr.candidate.commit===cc.source_commit&&cr.source.sha256===cc.current_source.sha256);
  C("current_case_root_auth",ca.status==="PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION"&&ca.candidate.commit===cc.source_commit);
  C("case_not_native_accepted",graph.pending[0].native_acceptance===null&&graph.pending[0].object===null);
  const oldCase=cc.previous_frozen_source;
  C("historical_case_source_preserved",oldCase.source_commit==="47a745402c0fea72bf5bfaea94250811aace412b"&&oldCase.source.sha256==="551ef560de949f5427a2a02ae0771cb27bc34bf829148b4a6b287897b3370f8a");
  C("current_case_full_type_same",cr.complete_source_type===J("current_case/PUBLIC_TYPES.json").complete_source_type);
  const role=J("AUTHOR_ROLE_AND_EXECUTION.json");
  for(const [k,v]of Object.entries(role.execution))C("no_execution_"+k,v===0);
  C("new_source_uncompiled",scope.compiled===false&&scope.native_acceptance===null&&scope.object===null&&scope.independent_source_review===null);
  C("prior_2917_not_rerun",J("CURRENT_DEPENDENCY_SELECTION.json").prior_author_data.rerun_here===false);
  C("prior_source_untouched",J("CURRENT_DEPENDENCY_SELECTION.json").frozen_parent_source_modified===false);
  const novelty=J("NOVELTY_AND_SCOPE_CHECK.json");
  C("no_Q17_eight_duplicate",novelty.duplicate_Q17_eight_lane===false);
  C("P21_zero_not_excluded",novelty.old_P21_zero_excluded===false);
  for(const r of novelty.checked_sources)C("bounded_source_novelty_"+r.file,!r.current_definition_present&&!r.new_endpoint_present);
  return {schema:1,status:out.every(x=>x.pass)?"PASS_DATA_SOURCE_ONLY_UNCOMPILED":"FAIL_DATA",check_count:out.length,failed:out.filter(x=>!x.pass).length,records:out,scope:{original_binders:17,original_premises:14,original_implications:5,accepted:59,pending:5,new_modules:1,endpoints:1,nodes:65,project_edges:102,standard_edges:5},execution:role.execution};
}