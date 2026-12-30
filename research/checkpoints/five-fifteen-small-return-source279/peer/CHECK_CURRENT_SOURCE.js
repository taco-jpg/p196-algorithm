function reviewSource279(I,H){
 const R=new Function(I.types.reader.text+";return makeTypeReader();")();
 const rows=[];const add=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const compact=s=>R.strip(s).replace(/\s+/g,"");
 const plain=R.normalizer({}),expanded=R.normalizer(I.types.definitions);
 const s=R.declaration(I.source.text,"same_selected_five_fifteen_small_return");
 const a=R.declaration(I.audit.text,"literal_same_selected_five_fifteen_small_return");
 const p=R.declaration(I.parent.text,"same_selected_base_one_five_nonzero_next_ports");
 const sourceClean=R.strip(I.source.text),auditClean=R.strip(I.audit.text);
 function block(raw,name){
  const m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(raw);
  if(!m)throw Error("Missing whole declaration "+name);
  const rest=raw.slice(m.index+m[0].length);
  const n=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);
  return raw.slice(m.index,n?m.index+m[0].length+n.index:raw.length).trim();
 }
 for(const b of I.ownBindings)add("current_whole_body:"+b.path,eq(H.fingerprint(I.ownFiles[b.path]),b.pin));
 for(const [name,b] of Object.entries(I.inputs))add("direct_input_identity:"+name,eq(H.fingerprint(b.text),b.pin));
 add("reviewed_type_reader_identity",eq(H.fingerprint(I.types.reader.text),I.types.reader.pin));
 add("source_descriptor_binding",eq(I.source.pin,I.descriptor.source));
 add("audit_descriptor_binding",eq(I.audit.pin,I.descriptor.full_literal_audit));
 add("sole_admitted273_import",eq([...sourceClean.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111BaseOneFiveNonzeroNextPortsCore"]));
 add("audit_sole_current_source_import",eq([...auditClean.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111FiveFifteenSmallReturnCore"]));
 add("source_namespace",sourceClean.includes("namespace P196.Research.OneEightLow111FiveFifteenSmallReturn\n"));
 add("audit_namespace",auditClean.includes("namespace P196.Research.OneEightLow111FiveFifteenSmallReturnLiteralAudit\n"));
 add("public_source_endpoint_count",[...sourceClean.matchAll(/^theorem\s/gm)].length===1);
 add("public_literal_endpoint_count",[...auditClean.matchAll(/^theorem\s/gm)].length===1);
 add("exact_source_queries",eq([...sourceClean.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]),["#check same_selected_five_fifteen_small_return","#print axioms same_selected_five_fifteen_small_return"]));
 add("exact_audit_queries",eq([...auditClean.matchAll(/^#(?:check|print axioms) .+$/gm)].map(m=>m[0]),["#check literal_same_selected_five_fifteen_small_return","#print axioms literal_same_selected_five_fifteen_small_return"]));
 for(const [name,expected] of [["autoImplicit","false"],["Elab.async","false"],["maxRecDepth","2048"],["maxHeartbeats","8000000"]]){
  add("source_option:"+name,sourceClean.includes("set_option "+name+" "+expected));
  add("audit_option:"+name,auditClean.includes("set_option "+name+" "+expected));
 }
 add("no_untrusted_proof_escape",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(sourceClean+auditClean));
 add("original22_and_full22",s.groups.length===22&&a.groups.length===22&&p.groups.length===22);
 const headerRows=[];
 for(let i=0;i<22;i++){
  const x=s.groups[i],y=p.groups[i],z=a.groups[i];
  add("unchanged_original_input:"+i+":"+x.name,x.name===y.name&&eq(plain(x.ast),plain(y.ast)));
  add("literal_input:"+i+":"+x.name,x.name===z.name&&eq(expanded(x.ast),plain(z.ast)));
  headerRows.push({position:i,name:x.name,source_normalized_sha256:H.fingerprint(JSON.stringify(expanded(x.ast))).sha256,literal_normalized_sha256:H.fingerprint(JSON.stringify(plain(z.ast))).sha256});
 }
 add("whole_parent_result_retained",s.resultAst[0]==="op"&&s.resultAst[1]==="∧"&&eq(plain(s.resultAst[2]),plain(p.resultAst)));
 add("complete_literal_result",eq(expanded(s.resultAst),plain(a.resultAst)));
 add("source_calls_parent_once",(s.body.match(/\bsame_selected_base_one_five_nonzero_next_ports\b/g)||[]).length===1);
 add("parent_applied_to_all_original_inputs",compact(s.body).includes(compact("same_selected_base_one_five_nonzero_next_ports P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit")));
 add("literal_exact_full_application",compact(a.body)===compact("by exact P196.Research.OneEightLow111FiveFifteenSmallReturn.same_selected_five_fifteen_small_return P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 const defs=I.types.definitions,old=I.priorTypes.definitions;
 for(const name of Object.keys(defs).filter(n=>n!=="FiveFifteenSmallReturn")){
  add("inherited_definition_map:"+name,!!old[name]&&eq(defs[name].params,old[name].params)&&eq(defs[name].ast,old[name].ast));
 }
 for(const [name,raw] of [["Admissible",I.foundation.text],["LowerMismatch",I.phase.text],["UpperMismatch",I.phase.text],["FiveNonzeroScalarPorts",I.parent.text],["BaseOneFiveNonzeroNextPorts",I.parent.text],["FiveFifteenSmallReturn",I.source.text]]){
  const d=R.defFrom(raw,name);add("actual_definition_binding:"+name,eq(d.params,defs[name].params)&&eq(d.ast,defs[name].ast));
 }
 add("matched_literal_provenance_explicit",I.types.matched_provenance.includes("accepted literal expansion")||I.types.matched_provenance.includes("admitted literal expansion"));
 const reached=new Set();function reach(t){if(!Array.isArray(t))return;if(t[0]==="id"&&defs[t[1]]&&!reached.has(t[1])){reached.add(t[1]);reach(defs[t[1]].ast);}for(const x of t)if(Array.isArray(x))reach(x);}
 for(const x of s.groups)reach(x.ast);reach(s.resultAst);
 add("map11_reached10_upper_unused",Object.keys(defs).length===11&&reached.size===10&&!reached.has("UpperMismatch"),{map_entries:11,reached:[...reached].sort()});
 let g=s.resultAst[3],guards=[];while(g[0]==="op"&&g[1]==="→"){guards.push(g[2]);g=g[3];}
 add("seven_conclusion_guards_no_new_inputs",guards.length===7&&eq(plain(g),plain(R.parse("FiveFifteenSmallReturn P U W L finish"))));
 add("unchanged_selected_finish",!/\b(?:Classical\.choose|choose|Exists\.choose)\b/.test(s.body)&&compact(s.body).includes("refine⟨parent,?_⟩"));
 const newDef=R.defFrom(I.source.text,"FiveFifteenSmallReturn");
 add("new_result_no_existential_reselection",!/\b(?:choose|Exists\.choose)\b|∃/.test(newDef.raw.body));
 add("same_n_j_k_l_indices",["let n := (((((finish+1)+1)+1)+1)+1)","let j := n+1","let k := j+1","let l := k+1"].every(x=>compact(newDef.raw.body).includes(compact(x))&&compact(s.body).includes(compact(x))));
 add("strict_return_not_termination",compact(newDef.raw.body).includes("Ul≤3∧Ul<Un")&&!/\b(?:terminates|termination|196|LychrelConjecture)\b/.test(newDef.raw.body));
 const copyNames=["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended"];
 const copies=[];
 for(const name of copyNames){const x=block(I.source.text,name),y=block(I.parent.text,name);add("exact_parent_helper:"+name,x===y);copies.push({name,current:H.fingerprint(x),origin:I.parent.pin});}
 const head="head_ten_next_three_low_zero",headText=block(I.source.text,head);
 add("exact228_head_helper",headText===block(I.reference228.text,head));copies.push({name:head,current:H.fingerprint(headText),origin:I.reference228.pin});
 add("37_private_helpers_8_copies",([...sourceClean.matchAll(/^private theorem /gm)].length===37)&&copies.length===8);
 add("no_omega_in_public_large_context",!/\bomega\b/.test(s.body));
 add("qualified_normalization_namespace",(s.body.match(/NormalizationBridge\.admissible_next/g)||[]).length===2&&!/(?<!\.)\badmissible_next\b/.test(s.body));
 const APIs=["carry_bounded","folded_carry_transition","folded_emission_no_overflow","folded_delay_update","folded_emission_overflow","next_column_overflow_outer","admissible_next"];
 for(const name of APIs)add("Foundation_API_present:"+name,new RegExp("^theorem "+name+"\\b","m").test(I.foundation.text));
 add("normalization_actual_namespace",I.foundation.text.indexOf("namespace NormalizationBridge")<I.foundation.text.indexOf("theorem admissible_next"));
 const phase=R.declaration(I.phase.text,"same_matched_ancestor_phase_step");
 add("actual_phase_has_matched_lower_upper",["Matched","LowerMismatch","UpperMismatch"].every(n=>phase.result.includes(n)));
 add("phase_at_j_same_matched9",compact(s.body).includes(compact("same_matched_ancestor_phase_step P U W j 9 hP kRoom hGrowP hPU (by decide) matchedNine")));
 add("phase_at_k_same_matched0",compact(s.body).includes(compact("same_matched_ancestor_phase_step P U W k 0 hP lRoom hGrowP hPU (by decide) matchedZero")));
 const fragments=[
 ["actual_parent_state_same_guards","have state := parent.2 pOne qEleven uNineBefore qFifteenBefore uFive nonzero"],
 ["actual_j_Q15_port","change FiveNonzeroScalarPorts (Q n) (U j) (T j) (R j) (Q j) a b c at ports"],
 ["k_interior_from_parent","change k<W at kRoom"],
 ["k_low_carry_transport","change carry U k=U j/10 at outU"],
 ["k_reflected_u_same_index","change a=(U k+ka)/10 at row"],
 ["k_reflected_t_same_index","change b=(T k+kb)/10 at row"],
 ["l_room_from_nonhead","have lRoom : l<W := room_after_nonhead P W k hP kRoom hP0 kNotHead"],
 ["l_reflected_r_same_index","have lRHigh : (R l+lc)/10=kc := (row_high R L l hR lL).symm"],
 ["actual_B_admissibility","have next := NormalizationBridge.admissible_next Q L hQ"],
 ["actual_C_admissibility","have next := NormalizationBridge.admissible_next B N hB"],
 ["actual_B_j_same_index","change B j=Q j%10+Q n+(Q j+d)/10 at bRowJ"],
 ["actual_Q_reflection_at_l","have lQHigh : kd=(Q l+ld)/10 := row_high Q L l hQ lL"],
 ["actual_growing_row_at_l","have row := row_grow Q L k hQ lL hcQ"],
 ["actual_B_nongrowth_at_l","have row := row_ng B N l hB lN hcB"],
 ["actual_D_small_at_l","have small := hsmall l lN"],
 ["actual_C_nongrowth_at_l","rw [row_ng C N l hC lN hcC] at small"],
 ["large_alternative_uses_Dsmall","(by simpa only [previousEighteen] using lBRow) lCRow smallL"],
 ["small_matched_uses_same_phase","have matchedSmall : Matched P W l (U l) := by"],
 ["further_room_proved_internally","have furtherRoom : l+1<W := by"],
 ["terminal_head_reflection","have reflected := hP.2.2.2.1 l lRoom"],
 ["terminal_actual_head_carries","have headZeros := head_ten_next_three_low_zero P U W L hP hU hT hLW hGrowP hPU hP0 hcU hcT"],
 ["terminal_high_index_one","have highIndex := terminal_high_index W L l hLW terminal"],
 ["terminal_obstruction_uses_Dsmall","(by simpa only [qThirteen] using lBRow) lCRow smallL"]
 ];
 for(const [id,fragment] of fragments)add(id,compact(s.body).includes(compact(fragment)));
 add("actual_parent_admission_status",I.admission.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 add("actual_parent_module_exact",I.admission.module==="OneEightLow111BaseOneFiveNonzeroNextPortsCore");
 add("actual_parent_source_exact",I.admission.source.git_blob_sha1===I.parent.pin.git_blob_sha1);
 add("actual_parent_full_audit_exact",I.admission.full_literal_audit.git_blob_sha1===I.parentAudit.pin.git_blob_sha1);
 add("actual_parent_three_gates",I.admission.native.three_stages.map(x=>x.kind).join("|")==="compile|default_replay|full_literal_audit");
 add("author_status_remains_source_only",I.descriptor.native_acceptance===null&&I.descriptor.independent_review===null);
 return {schema:"p196-source279-current-independent-comparisons-v1",reviewer:{logical_agent:"/root/audit_existing",actor:951},rows,counts:{comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length},failed:rows.filter(x=>!x.pass),type_summary:{original_inputs:22,full_literal_inputs:22,headerRows,source_result_normalized:H.fingerprint(JSON.stringify(expanded(s.resultAst))),literal_result_normalized:H.fingerprint(JSON.stringify(plain(a.resultAst))),reached_definitions:[...reached].sort(),map_entries:11},copies,qualification:"Current independent static comparisons only. Author129 and scalar187 were not rerun. No Lean/native/provider/old-suite/ref execution; full-history existence and global termination are not inferred."};
}
