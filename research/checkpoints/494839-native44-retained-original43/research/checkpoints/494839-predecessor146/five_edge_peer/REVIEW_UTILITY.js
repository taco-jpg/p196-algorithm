function reviewWitness17(H, extract, I) {
  const checks=[], matrix=[], same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);}
  for(const [name,r] of Object.entries(I.inputs))check("full_pin_"+name,same(H.pin(r.text),r.pin));
  const src=I.inputs.source.text, ds=extract(src), by=new Map(ds.map(x=>[x.name,x]));
  check("eight_complete_declarations",ds.length===8);
  check("only_exact_original_import",same(src.split("\n").filter(l=>l.startsWith("import ")),["import P196.W20ScalarT240.ExceptionalPrefix"]));
  check("namespace_exact",src.includes("namespace W20ScalarT240.Terminal17ResidualPrefixWitnesses"));
  check("no_unproved_placeholder_or_native_execution",!(/\bsorry\b|\badmit\b|native_decide|skipKernelTC/.test(src)));
  check("three_exact_axiom_prints",same(src.split("\n").filter(l=>l.startsWith("#print axioms ")),[
    "#print axioms every_witness_valid","#print axioms witnesses_cover_parameters",
    "#print axioms every_residual_parameter_has_five_edge_prefix_trace"]));
  check("kernel_validation_statement",by.get("every_witness_valid").full==="theorem every_witness_valid : witnesses.all traceB=true := by\n  decide +kernel");
  check("kernel_parameter_coverage_statement",by.get("witnesses_cover_parameters").full==="theorem witnesses_cover_parameters : witnesses.map parameter=parameters := by\n  decide +kernel");
  check("trace_has_six_rows_five_carries",same([...by.get("Trace").full.matchAll(/^  ([qc]\d+) : (List Nat|Nat)$/gm)].map(m=>[m[1],m[2]]),[...Array.from({length:6},(_,i)=>["q"+(17+i),"List Nat"]),...Array.from({length:5},(_,i)=>["c"+(17+i),"Nat"])]));
  const edgeLines=[...by.get("traceB").full.matchAll(/partialEdgeB (\d+) w\.q(\d+) w\.q(\d+) w\.c(\d+)/g)].map(m=>m.slice(1).map(Number));
  check("same_shared_five_edges",same(edgeLines,Array.from({length:5},(_,i)=>[17+i,17+i,18+i,17+i])));
  check("initial_depth13",by.get("traceB").full.includes("decide (w.q17.length=13)"));
  const expectedParam="def parameter (w : Trace) : List Nat :=\n  [w.q21.getD 9 0,\n   (w.q21.getD 10 0+(w.q21.getD 11 0+w.c21)/10)/10,\n   w.q22.getD 10 0,w.q22.getD 11 0]";
  check("complete_parameter_definition",by.get("parameter").full===expectedParam);
  const lin=I.lineage.items;
  check("156_unique_parameters",lin.length===156&&new Set(lin.map(x=>JSON.stringify(x.parameter))).size===156);
  const expectedWitness="def witnesses : List Trace := [\n"+lin.map(x=>"  ⟨"+x.rows.map(r=>JSON.stringify(r)).join(",")+","+x.carries.join(",")+"⟩").join(",\n")+"]";
  const expectedParameters="def parameters : List (List Nat) := [\n"+lin.map(x=>"  "+JSON.stringify(x.parameter)).join(",\n")+"]";
  check("entire_witness_body_from_lineage",by.get("witnesses").full===expectedWitness);
  check("entire_parameter_body_from_lineage",by.get("parameters").full===expectedParameters);
  const endpoint=by.get("every_residual_parameter_has_five_edge_prefix_trace");
  check("endpoint_is_only_finite_trace_existence",endpoint.type.endsWith("∃w : Trace, traceB w=true ∧ parameter w=p"));
  check("endpoint_map_preimage_and_all_proof",endpoint.body===`by
  have hmap : p∈witnesses.map parameter := by
    rw [witnesses_cover_parameters]
    exact hp
  obtain ⟨w,hw,heq⟩ := List.mem_map.mp hmap
  exact ⟨w,(List.all_eq_true.mp every_witness_valid) w hw,heq⟩`);
  check("explicit_scope_comment",src.includes("No complete cap, right endpoint,\nphase36 condition, later continuation or infinite orbit is asserted."));
  check("source_only_lineage_status",I.lineage.status==="DATA_FORMATTED_SOURCE_NOT_INVOKED");
  check("lineage_source_and_manifest_pins",same(I.lineage.source,I.inputs.source.pin)&&same(I.lineage.earlier_manifest,I.inputs.data_manifest.pin));
  check("saved_execution_program_and_boundary",same(I.execution.program,I.inputs.program.pin)&&same(I.execution.boundary,I.inputs.boundary.pin));
  check("saved_execution_exact_manifest",same(I.execution.data_manifest,I.inputs.data_manifest.pin));
  check("saved_execution_once_no_Lean",I.execution.status==="COMPLETED_ONCE_NO_ADDITIONAL_ROOT_CUT"&&I.execution.Lean_invocations===0&&I.execution.old_model_replays===0);
  check("all_30_original_chunk_pins",same(I.execution.chunks,I.manifest.chunks)&&I.manifest.chunks.length===30);
  check("fixed19_all12_chunk_pins",same(I.boundary.inputs.fixed19_chunks,I.fixedManifest.chunks)&&I.fixedManifest.chunks.length===12);
  for(const c of I.chunks){check("chunk_identity_"+c.kind+"_"+c.start,same(H.pin(c.record.text),c.record.pin));check("chunk_count_"+c.kind+"_"+c.start,c.record.value.start===c.start&&c.record.value.kind===c.kind&&c.record.value.items.length===c.count);}
  for(const c of I.fixedChunks){check("fixed_chunk_identity_"+c.kind+"_"+c.start,same(H.pin(c.record.text),c.record.pin));check("fixed_chunk_count_"+c.kind+"_"+c.start,c.record.value.start===c.start&&c.record.value.kind===c.kind&&c.record.value.items.length===c.count);}
  check("saved_whole_earlier_counts",I.main.graph17.length===7183&&I.main.graph18.length===3843&&I.main.records.length===3489);
  check("saved_fixed19_counts",I.fixed.records.length===3489&&I.fixed.targets.length===1157);
  const sorted=a=>a.map(x=>JSON.stringify(x)).sort();
  const keys=sorted(lin.map(x=>x.parameter));
  for(const [mode,v]of Object.entries(I.manifest.modes))check("parameter_set_matches_saved_"+mode,v.roots===156&&v.triples===31&&same(keys,sorted(v.surviving_parameters.map(p=>[p.V,p.K,p.x,p.y]))));
  const savedMap=new Map(I.manifest.modes.four17.witnesses.map(w=>[w.parameter,w.witness]));
  const row22Map=new Map(I.manifest.modes.four17.surviving_parameters.map(p=>[[p.V,p.K,p.x,p.y].join(","),p.row]));
  const prefixes=I.manifest.known_prefixes;
  for(let i=0;i<lin.length;i++){
    const w=lin[i], l=w.lineage, r=I.main.records[l.record], g=r.groups[l.group], p17=I.main.graph17[l.p17], p18=I.main.graph18[l.p18];
    const fr=I.fixed.records[l.fixed19], target=I.fixed.targets[fr.target], st=target.states[g.state19], pre=I.inverse.preimages[fr.preimage], c=pre.phase20_contexts[fr.context], future=pre.witnesses[l.future];
    const expectedRows=[
      (p17.branch==="A"?prefixes.p17A:prefixes.p17B).concat([p17.tenth,...p17.tail]),
      prefixes.p18.concat([p18.T,...p18.tail]),
      prefixes.p19.concat([c.E===6?12:17,...st.slice(0,3)]),
      [12,15,9,3,3,14,2,16,15,c.E,c.X,c.Y,c.Z],pre.row21,row22Map.get(w.parameter.join(","))
    ];
    const flags={
      all_rows_exact:same(w.rows,expectedRows),
      all_carries_exact:same(w.carries,[p17.c17,p18.c18,st[3],c.c20,pre.c21]),
      row_lengths_exact:same(w.rows.map(q=>q.length),[13,13,13,13,12,12]),
      coefficient_bounds:w.rows.every(q=>q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)),
      carry_bits:w.carries.every(x=>x===0||x===1),
      saved_root_parameter:same(w.parameter,[pre.V,pre.K,pre.x,pre.y]),
      saved_chosen_group:same(savedMap.get(w.parameter.join(",")),{record:l.record,group:l.group}),
      record_fixed19:r.fixed19_record===l.fixed19,
      parent17_index:p17.id===l.p17&&p17.parent18===l.p18,
      parent18_index:p18.id===l.p18,
      p17_in_p18:p18.predecessors17.includes(l.p17),
      p18_in_group:g.predecessors18.includes(l.p18),
      p17_in_three_group:g.predecessors17_three.includes(l.p17),
      p17_in_four_group:g.predecessors17_four.includes(l.p17),
      future_three_member:g.future_three.includes(l.future),
      future_four_member:g.future_four.includes(l.future),
      fixed19_selected_choice:fr.choices.some(x=>x[0]===g.state19&&x[1]===l.future&&x[2]===1&&x[3]===1),
      target_context_exact:same([target.E,target.X,target.Y,target.Z],[c.E,c.X,c.Y,c.Z]),
      parent18_E:p18.E===c.E,
      parent18_to19_carry:p18.c19===st[3]&&p18.low19===st[4],
      saved_clock_one18:p18.clock_one_ok===true,
      saved_three17:p17.three17_ok===true,
      context_moving_compatible:c.moving_compatible===true,
      context_c21:c.c21===pre.c21,
      saved_future_three:future.three_ok===true,
      saved_downstream_four:future.future_four_ok===true
    };
    for(const [name,pass]of Object.entries(flags))check("witness_"+i+"_"+name,pass);
    matrix.push({index:i,parameter:w.parameter,lineage:l,expected_rows_pin:H.pin(JSON.stringify(expectedRows)),expected_carries:[p17.c17,p18.c18,st[3],c.c20,pre.c21],checks:flags,extra_future21_four_flag:future.four_ok});
  }
  const apiNames=["partialEdgeB","partialRaw"];
  const APIs=extract(I.inputs.exceptional.text).filter(d=>apiNames.includes(d.name)).map(d=>({module:"P196.W20ScalarT240.ExceptionalPrefix",source:I.inputs.exceptional.pin,...d}));
  check("both_full_defining_apis",APIs.length===2);
  const allowed=["decide (t < 240)","decide (0 < src.length)","src.all (fun x => decide (x ≤ 18))","dst.all (fun x => decide (x ≤ 18))","decide (inward ≤ 1)","decide ((norm src.reverse inward).2 = leftHigh t (cut t))","decide ((partialRaw t src inward).drop 1 = dst)","else decide (partialRaw t src inward = dst)"];
  const edge=APIs.find(d=>d.name==="partialEdgeB").full;
  for(const clause of allowed)check("accepted_edge_clause_"+clause,edge.includes(clause));
  return {schema:"p196-phase17-five-edge-witness-independent-comparison-v1",status:"SOURCE_MATH_API_LINEAGE_PASS_NOT_NATIVE",source:I.inputs.source.pin,lineage:I.inputs.lineage.pin,complete_declarations:ds,defining_apis:APIs,input_pins:Object.fromEntries(Object.entries(I.inputs).map(([k,r])=>[k,r.pin])),read_original_chunks:I.chunks.map(c=>({kind:c.kind,start:c.start,count:c.count,...c.record.pin})),read_fixed19_chunks:I.fixedChunks.map(c=>({kind:c.kind,start:c.start,count:c.count,...c.record.pin})),checks_count:checks.length,checks,witness_comparisons:matrix,scope:{normalized_phases:[17,18,19,20,21],rows:[17,18,19,20,21,22],widths:[13,13,13,13,12,12],complete_caps_claimed:false,later_phase36_claimed:false,three_four_row_conditions_in_theorem:false,all_trace_predicates_executed_by_reviewer:false,model_calls:0,Lean_invocations:0},qualification:"The two closed Boolean propositions remain uncompiled. All source bodies, literal witnesses, parameter sets and selected saved lineage were independently compared without evaluating partialRaw/partialEdgeB or replaying the inverse model. Extra saved filter flags are lineage, not additional Lean conclusions."};
}