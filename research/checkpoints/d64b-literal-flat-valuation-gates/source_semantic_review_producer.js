function reviewFlatValuationSources(d, identity) {
  const checks=[];
  function check(name, actual, expected) {
    const pass=JSON.stringify(actual)===JSON.stringify(expected);
    checks.push({name,pass,actual,expected});
    if(!pass) throw new Error(name+": mismatch");
  }
  function has(name, raw, fragment) {check(name,raw.includes(fragment),true);}
  function pin(name, raw, wanted) {
    const got=identity(raw);
    for(const k of ["bytes","sha256","git_blob"]) check(name+"."+k,got[k],wanted[k]);
    return got;
  }
  function slice(raw,a,b) {
    const x=raw.indexOf(a),y=raw.indexOf(b,x+a.length);
    if(x<0||y<0)throw new Error("missing bounded source block");
    return raw.slice(x,y);
  }
  const p=JSON.parse(d.packet),old=JSON.parse(d.oldPacket),s=d.source;
  pin("final_packet",d.packet,d.packetPin);pin("final_source",s,p.source);
  pin("old_packet",d.oldPacket,p.previous_preparation);
  pin("old_source",d.oldSource,p.explicit_padding_argument_repair.old_source);
  check("packet_embeds_exact_source",p.source_text,s);
  const edit=p.explicit_padding_argument_repair;
  check("old_edit_occurrences",d.oldSource.split(edit.before).length-1,1);
  check("new_edit_occurrences",s.split(edit.after).length-1,1);
  check("exact_forward_edit",d.oldSource.replace(edit.before,edit.after),s);
  check("exact_inverse_edit",s.replace(edit.after,edit.before),d.oldSource);
  check("ten_statement_records_unchanged",p.endpoint_statement_hashes,old.endpoint_statement_hashes);
  check("ten_endpoint_names_unchanged",p.endpoints,old.endpoints);
  check("endpoint_count",p.endpoints.length,10);
  const audited=[...s.matchAll(/^#print axioms ([^\n]+)$/gm)].map(x=>"N76LiteralBridge.FlatValuation."+x[1]);
  check("ten_exact_print_axioms",audited,p.endpoints);
  for(const endpoint of p.endpoints) {
    const row=p.endpoint_statement_hashes[endpoint];pin("statement."+endpoint,row.text,row);
    has("source_statement."+endpoint,s,row.text);
  }
  for(const name of ["source_only","canonical_gate_accepted","compiler_invocations","predicate_evaluations","model_or_query_execution","ref_activations"])
    check("prepared_state."+name,p[name],name==="source_only"?true:name==="canonical_gate_accepted"?false:0);
  check("only_direct_import",[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),["P196.N76LiteralBridge.FrozenVector"]);
  check("no_unchecked_proof_declarations",/\b(sorry|admit|unsafe|native_decide|axiom)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),false);
  check("async_disabled",s.includes("set_option Elab.async false"),true);
  check("heartbeat_limit",s.includes("set_option maxHeartbeats 8000000"),true);
  for(const [name,raw] of Object.entries(d.raw)) pin("input."+name,raw,d.pins[name]);
  const fv=d.raw.FrozenVector,ir=d.raw.IntegerRows,model=d.raw.original_model,domains=d.raw.original_domains;
  const drivers=JSON.parse(d.raw.original_driver).full_exact_sources;
  for(const [name,row] of Object.entries(drivers))pin("retained_container_source."+name,row.text,row);
  const driver=drivers.driver.text;
  const lowBlock=slice(s,"def lowIndex","/-- An exact finite slice");
  has("low_address",lowBlock,"14592 + 65 * t + j");
  has("high_address",lowBlock,"29412 + 65 * t + j");
  has("q_address_delegates",lowBlock,"z (qIndex t j)");
  has("accepted_q_address",fv,"def qIndex (t j : Nat) : Nat := (t % 228) * 64 + j");
  has("original_q_address",model,"q=lambda t,j:(t%period)*width+j");
  has("original_low_address",model,"l=lambda t,j:nq+t*(width+1)+j");
  has("original_high_address",model,"h=lambda t,j:nq+nc+t*(width+1)+j");
  check("width_period_q_count",64*228,14592);
  check("width_period_carry_count",65*228,14820);
  check("high_block_start",14592+14820,29412);
  check("total_cell_count",14592+2*14820,44232);
  has("original_nonnegative_and_binary_bounds",model,"vlo=np.zeros(nv);vhi=np.ones(nv);vhi[:nq]=18");
  has("domain_q_range",domains,"self.q=[[var(range(19)) for _ in range(width)] for t in range(228)]");
  has("domain_L_range",domains,"self.L=[[var(range(2)) for _ in range(width+1)] for t in range(228)]");
  has("domain_H_range",domains,"self.H=[[var(range(2)) for _ in range(width+1)] for t in range(228)]");
  const constraints=slice(s,"structure FlatRows","/-- The exact eight ordered");
  check("flat_constraint_fields",[...constraints.matchAll(/^  ([a-z_]+) :/gm)].map(x=>x[1]),
    ["q_bound","low_bit","high_bit","low_input","high_input","prefix_zero","prefix_one","suffix_zero","suffix_one","low_digit","high_digit","full_output"]);
  check("no_circular_row_premises",/\b(LinearRows|VectorRows228|CarryRows|First228|Accept)\b/.test(constraints),false);
  const pairs=[
    ["low_input","lowValue z t 0 = (tableFrame (t % 76)).lowIn","vlo[l(t,0)]=vhi[l(t,0)]=f['lowIn']"],
    ["high_input","highValue z t 64 = (tableFrame (t % 76)).highIn","vlo[h(t,width)]=vhi[h(t,width)]=f['highIn']"],
    ["prefix_zero","1 ≤ highValue z t 0","if not f['prefix0']:vlo[h(t,0)]=1"],
    ["prefix_one","highValue z t 0 ≤ 0","if not f['prefix1']:vhi[h(t,0)]=0"],
    ["suffix_zero","1 ≤ lowValue z t 64","if not f['suffix0']:vlo[l(t,width)]=1"],
    ["suffix_one","lowValue z t 64 ≤ 0","if not f['suffix1']:vhi[l(t,width)]=0"]
  ];
  for(const [name,lean,python]of pairs){has("constraint."+name,constraints,lean);has("original."+name,model,python);}
  has("original_low_residual",model,"a=([(q(t,j),1),(l(t,j),1),(l(t,j+1),-10)],0)");
  has("original_high_residual",model,"b=([(q(t,j),1),(h(t,j+1),1),(h(t,j),-10)],0)");
  has("flat_low_residual",s,"(qValue z t j : Int) + (lowValue z t j : Int) -\n    10 * (lowValue z t (j + 1) : Int)");
  has("flat_high_residual",s,"(qValue z t j : Int) + (highValue z t (j + 1) : Int) -\n    10 * (highValue z t j : Int)");
  has("low_ascending",s,"cells (lowValue z t) 0 65");
  has("high_descending",s,"backCells (highValue z t) 65");
  has("descending_definition",s,"| n + 1 => f n :: backCells f n");
  has("low_affine_control",s,"linearPadding f.lowHead0 f.lowHead1 (lowValue z t 64)");
  has("left_affine_control",s,"linearPadding f.highLeft0 f.highLeft1 (highValue z t 0)");
  has("right_affine_control",s,"linearPadding f.highRight0 f.highRight1 (lowValue z t 64)");
  has("original_affine",model,"return [([(carry,b-a)],a) for a,b in zip(x0,x1)]");
  has("original_low_window",model,"low=dl+padding('lowHead',l(t,width))");
  has("original_high_window",model,"high=padding('highLeft',h(t,0))+dh+padding('highRight',l(t,width))");
  has("accepted_affine",ir,"(a : Int) + ((b : Int) - (a : Int)) * (c : Int)");
  const sum=slice(s,"def SumRows","/-- The independently addressed");
  has("sum_empty",sum,"| [], [], [] => True");
  has("sum_complete_columns",sum,"| a :: A, b :: B, c :: C => a + b = c ∧ SumRows A B C");
  has("sum_length_mismatch_fails",sum,"| _, _, _ => False");
  has("same_next_address",s,"cells (fun j => (qValue z (t + 1) j : Int)) 0 64");
  has("left_border",s,"castWord f.targetLeft ++");
  has("right_border",s,"castWord f.targetRight)");
  has("original_whole_target",model,"terms=terms+[(q(t+1,j-len(left)),-1)];target=0;kind='same_next_word'");
  has("original_left_border",model,"if j<len(left):target=left[j];kind='left_border'");
  has("original_right_border",model,"elif j>=len(left)+width:target=right[j-len(left)-width];kind='right_border'");
  has("original_full_width",model,"assert len(low)==len(high)==width+1");
  has("original_border_width",model,"assert len(left)+len(right)==1");
  has("planned_frame_shape",s,"have h : ∀ i : Fin 76, FrameShape (tableFrame i.val) := by\n    unfold FrameShape\n    decide");
  has("decode_exact",s,"def decode (z : Nat → Nat) : List Nat := cells z 0 44232");
  has("same_word_bridge",s,"word64 (decode z) t = qCells z t");
  has("constructs_actual_carry_witnesses",s,"refine ⟨hb, lowCarries z t, highCarries z t,");
  has("same_h_input",s,"h.low_input t ht, h.high_input t ht, hl, hh, hlb, hhb");
  has("reverse_high_residual_transport",s,"rw [cells_reverse, backward_residuals, ← cells_reverse, List.reverse_reverse]");
  has("full_sum_to_window",s,"have hout := sum_rows_sound _ _ _ (h.full_output t ht)");
  has("original_First228_consumer",s,"integer_rows228_original _ (vector_rows_integer_rows _ (flat_rows_vector_rows z h))");
  has("actual_last_edge_consumer",s,"vector_rows_last_edge _ (flat_rows_vector_rows z h)");
  has("all_three_lap_consumer",s,"rw [qIndex_lap]");
  has("flat_assignment_uses_values",s,"∀ p ∈ ownedAssignments, z p.1 = p.2");
  has("accepted_ordered_assignments",fv,"[(62,1),(0,17),(61,5),(59,5),(58,10),(57,14),(56,9),(1,4)]");
  has("original_ordered_assignments",driver,"PREDICATE=[[62,1],[0,17],[61,5],[59,5],[58,10],[57,14],[56,9],[1,4]]");
  has("same_final_word",s,"owned_vector_first228_prefix _ (flat_rows_vector_rows z hrows)\n    (flat_owned_vector z hown)");
  has("core_getLastD_cons",d.raw.list_basic,"theorem getLastD_cons {a b : α} {l} : getLastD (b::l) a = getLastD l b");
  has("core_getLastD_concat",d.raw.list_lemmas,"theorem getLastD_concat {a b} {l : List α} : (l ++ [b]).getLastD a = b");
  for(const name of ["List.reverse_append","List.reverse_cons","List.reverse_nil","List.nil_append","List.map_cons","List.length_cons","List.zipWith_cons_cons","List.map_append","List.reverse_reverse","List.mem_reverse"])
    check("reviewed_list_api_used."+name,s.includes(name),true);
  const g=JSON.parse(d.raw.accepted_gate),e=JSON.parse(d.raw.accepted_execution),peer=JSON.parse(d.raw.accepted_peer),f=JSON.parse(d.raw.accepted_frozen),pub=JSON.parse(d.raw.accepted_publication),h=JSON.parse(d.raw.handoff);
  check("gate_status",g.status,"PASS_EXACT_REMOTE_CANONICAL_BUILD_REPLAY_AND_AXIOMS");
  check("execution_status",e.status,"PASS");check("execution_once",e.validator_runs,1);check("execution_zero",e.validator_returncode,0);check("execution_no_failure",e.failure,null);
  check("peer_status",peer.status,"PASS");check("frozen_status",f.status,"PASS");check("publication_status",pub.status,"PUBLISHED_EXACT_READBACK");
  check("all_comments_exact",pub.all_comment_readbacks_exact,true);check("all_sources_exact",pub.full_source_reconstruction_exact,true);
  for(const [role,rec]of Object.entries({gate:g,execution:e,peer,publication:pub,handoff:h}))check(role+".canonical_commit",rec.source_commit,p.direct_dependency.canonical_commit);
  check("frozen.canonical_commit",f.canonical.commit,p.direct_dependency.canonical_commit);
  check("frozen.canonical_tree",f.canonical.tree,p.direct_dependency.canonical_tree);
  for(const [key,v] of Object.entries({run_id:51765064641,job_id:160028964162,artifact_id:17840586957})){
    check("gate."+key,g[key],v);check("peer."+key,peer[key],v);check("frozen."+key,f.canonical[key],v);
    check("execution."+key,e["canonical_"+key],v);check("publication."+key,pub["canonical_"+key],v);
  }
  check("execution_active_gate",e.gate.sha256,d.pins.accepted_gate.sha256);
  check("peer_active_gate",peer.validated_gate_sha256,d.pins.accepted_gate.sha256);
  check("peer_active_execution",peer.validation_execution_sha256,d.pins.accepted_execution.sha256);
  for(const [role,record]of Object.entries({frozen:f,publication:pub})){
    check(role+".active_gate",(record.canonical_gate||record.gate).sha256,d.pins.accepted_gate.sha256);
    check(role+".active_execution",record.validator_execution.sha256,d.pins.accepted_execution.sha256);
    check(role+".active_peer",record.independent_actual_artifact_review.sha256,d.pins.accepted_peer.sha256);
  }
  check("publication_active_frozen",pub.frozen_manifest.sha256,d.pins.accepted_frozen.sha256);
  for(const [role,key]of Object.entries({gate:"accepted_gate",execution:"accepted_execution",peer:"accepted_peer",frozen:"accepted_frozen",publication:"accepted_publication"}))
    for(const field of ["bytes","sha256","git_blob"])check("handoff."+role+"."+field,h.accepted_records[role][field],d.pins[key][field]);
  for(const [module,key]of Object.entries({"P196.N76LiteralBridge.FrozenVector":"FrozenVector","P196.N76LiteralBridge.IntegerRows":"IntegerRows"})){
    const row=f.all_source_identities[module];
    for(const field of ["bytes","sha256","git_blob"])check("accepted_source."+module+"."+field,row[field],d.pins[key][field]);
  }
  check("accepted_direct_source_gate",g.modules["P196.N76LiteralBridge.FrozenVector"].source.sha256,d.pins.FrozenVector.sha256);
  check("accepted_publication_source",pub.selected_source_identities["P196.N76LiteralBridge.FrozenVector"].sha256,d.pins.FrozenVector.sha256);
  check("accepted_direct_fresh",g.fresh_official_replays,1);check("accepted_direct_reused",g.accepted_unchanged_official_replays,0);
  check("original_correspondence_preserved",JSON.parse(d.raw.correspondence).status,"PASS_SOURCE_CORRESPONDENCE_WITH_EXPLICIT_FORMALIZATION_LIMITS");
  return {schema:"p196-flat-valuation-independent-source-comparison-v1",status:"PASS_SOURCE_TEXT_IDENTITY_AND_ACCEPTED_INPUT_BINDINGS",source:p.source,packet:d.packetPin,checks_passed:checks.length,checks,
    activities:{source_text_and_json_only:true,compiler_runs:0,predicate_evaluations:0,model_imports:0,solver_queries:0,validator_runs:0,artifact_downloads:0,ref_mutations:0},
    qualifications:["This comparison accompanies independent manual semantic/API inspection. It is not a Lean compiler or proof acceptance.","The single new Fin76 frame-shape obligation remains unevaluated.","No Python/NumPy/SciPy/CSP runtime or partial-mask-to-total-witness soundness is asserted."]};
}