function reviewThrough36(input,H) {
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
 const add=(name,pass)=>checks.push({name,pass:!!pass});
 const api=input.api,src=input.source.text,docs=new Map(input.documents.map(d=>[d.pin.git_blob,d])),data=input.data.value;
 for(const d of input.documents)add("source_pin:"+d.path,eq(H.pin(d.text),d.pin));
 add("own_count25",api.own.length===25);add("called_count14",api.called.length===14);
 for(const kind of ["own","called"])for(const r of api[kind]){
  const d=docs.get(r.source.git_blob),tag=kind+":"+r.name;
  add(tag+":source_exists",!!d);add(tag+":full_split",r.type+r.separator+r.body===r.full);
  add(tag+":full_pin",eq(H.pin(r.full),r.full_pin));add(tag+":type_pin",eq(H.pin(r.type),r.type_pin));add(tag+":body_pin",eq(H.pin(r.body),r.body_pin));
  add(tag+":char_interval",!!d&&d.text.slice(r.char_start,r.char_end)===r.full);
  add(tag+":byte_interval",!!d&&H.utf8(d.text.slice(0,r.char_start)).length===r.start_byte&&H.utf8(d.text.slice(0,r.char_end)).length===r.end_byte);
 }
 const own=n=>api.own.find(r=>r.name===n),called=n=>api.called.find(r=>r.name===n);
 const head=JSON.parse(called("head27").body.trim()),layers=new Map(data.layers.map(x=>[x.phase,x]));
 add("source_import_exact",eq([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.Terminal22Selected16CodeOneThirdThrough27"]));
 add("prior_source_identity",data.input.source.git_blob===api.prior_source.git_blob);
 add("input_head_exact",eq(data.input.head,head));
 add("source_pAt27_singleton",norm(own("pAt27").body)==="[head27]");
 add("all_phases27_36",eq(data.layers.map(x=>x.phase),Array.from({length:10},(_,i)=>27+i)));
 add("all_recorded_counts",eq(data.layers.map(x=>x.rows.length),[1,2,2,4,4,8,8,16,18,36]));
 add("input_scope12_to10",data.scope.from===27&&data.scope.to===36&&data.scope.initial_depth===12&&data.scope.final_depth===10);
 add("no_original_filters",data.scope.gate_filters===0&&data.scope.edge_filters===0&&data.scope.guard_filters===0);
 const literalLayers=[];
 for(let s=27;s<=36;s++){
  const rows=s===27?[head]:JSON.parse(own("pAt"+s).body.trim()),layer=layers.get(s);
  add("phase"+s+":source_rows_exact",eq(rows,layer.rows));
  add("phase"+s+":all_depths",rows.every(q=>q.length===layer.depth));
  add("phase"+s+":all_digits",rows.every(q=>q.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
  add("phase"+s+":unique_rows",new Set(rows.map(q=>JSON.stringify(q))).size===rows.length);
  literalLayers.push({phase:s,depth:layer.depth,rows});
 }
 add("recorded126_pairs",data.pairs===126&&data.transitions.length===126);
 const seen=new Set();
 for(let i=0;i<data.transitions.length;i++){
  const r=data.transitions[i],layer=layers.get(r.phase),next=layers.get(r.phase+1),key=r.phase+"/"+r.source_index+"/"+r.inward;
  add("branch"+i+":phase_and_bit",r.phase>=27&&r.phase<=35&&(r.inward===0||r.inward===1));
  add("branch"+i+":source_index_and_row",!!layer&&Number.isInteger(r.source_index)&&r.source_index>=0&&r.source_index<layer.rows.length&&eq(r.source,layer.rows[r.source_index]));
  add("branch"+i+":unique_labeled_pair",!seen.has(key));seen.add(key);
  add("branch"+i+":saved_target_in_next",!!next&&next.rows.some(q=>eq(q,r.target)));
  add("branch"+i+":saved_raw_crop",Array.isArray(r.raw)&&r.raw.length===layer.depth&&eq(r.target,r.raw.slice(r.phase%4===0?1:0,next.depth+(r.phase%4===0?1:0))));
 }
 for(let s=27;s<=35;s++){
  const layer=layers.get(s),next=layers.get(s+1),r=own("step"+s);
  add("phase"+s+":both_saved_bits",layer.rows.every((q,i)=>seen.has(s+"/"+i+"/0")&&seen.has(s+"/"+i+"/1")));
  add("phase"+s+":advance_depth",next.depth===layer.depth-(s%4===0?1:0));
  add("phase"+s+":finite_type",norm(r.type)===norm("theorem step"+s+" : ∀ c : Fin 2, pAt"+s+".all (fun q => decide (forwardPrefix "+s+" q c.val "+next.depth+" ∈ pAt"+(s+1)+"))=true "));
  add("phase"+s+":finite_body",norm(r.body)==="bydecide+kernel");
  add("phase"+s+":actual_call",norm(own("caps_head27_to36").body).includes(norm("caps_forward_mem width rows hc b hb "+s+" (by decide) "+layer.depth+" (by decide) (by omega) "+next.depth+" (by decide) pAt"+s+" pAt"+(s+1)+" h"+s+" step"+s)));
  add("phase"+s+":existing_api_bound",s<=52&&layer.depth>0&&layer.depth<=12);
 }
 const actual=own("caps_head27_to36");
 add("exact_nine_actual_calls",(actual.body.match(/\bcaps_forward_mem\b/g)||[]).length===9);
 add("generic_width12",actual.type.includes("(hw12 : 12≤width)")&&own("caps_head27_fifth36").type.includes("(hw12 : 12≤width)"));
 add("generic_actual_entry",actual.type.includes("(hhead : (rows.getD (b+27) []).take 12=head27)"));
 add("same_initial_singleton",norm(actual.body).includes(norm("simp only [pAt27,List.mem_singleton,hhead]")));
 add("same_final_member",norm(actual.body).endsWith("exacth36"));
 add("endpoint_field_statement",norm(own("endpoint_fifth").type)===norm("theorem endpoint_fifth : pAt36.all (fun q => decide (q.getD 4 0=13))=true "));
 add("endpoint_field_body",norm(own("endpoint_fifth").body)==="bydecide+kernel");
 add("saved_field13",layers.get(36).rows.every(q=>q[4]===13));
 add("private_take_helper_exact_type",norm(own("take10_fifth").type)===norm("private theorem take10_fifth (q : List Nat) : (q.take 10).getD 4 0=q.getD 4 0 "));
 add("private_take_helper_five_cases",(own("take10_fifth").body.match(/cases q with/g)||[]).length===5);
 add("private_kernel_name_not_invented",own("take10_fifth").qualified_name===null&&own("take10_fifth").kernel_name_not_claimed===true);
 add("actual_field_uses_same_membership",norm(own("caps_head27_fifth36").body).includes(norm("List.all_eq_true.mp endpoint_fifth _ hm")));
 add("actual_field_take_rewrite",norm(own("caps_head27_fifth36").body).includes(norm("rw [take10_fifth] at hf")));
 for(const n of ["caps_pending_third_one_endpoint36","caps_gate_filtered_code_one_endpoint36"]){
  const r=own(n);
  add(n+":width15_preserved",r.type.includes("(hw15 : 15≤width)"));
  add(n+":same_packed_code",norm(r.type).includes(norm("1= highCarry (b+22) (rows.getD (b+22) []) 12+2*highCarry (b+23) (rows.getD (b+23) []) 12+4*highCarry (b+24) (rows.getD (b+24) []) 12")));
  add(n+":same_actual_endpoint",norm(r.type).includes(norm("(rows.getD (b+36) []).take 10∈pAt36")));
  add(n+":same_actual_field",norm(r.type).includes(norm("(rows.getD (b+36) []).getD 4 0=13")));
 }
 add("pending_exact_prior_call",norm(own("caps_pending_third_one_endpoint36").body).includes(norm("caps_pending_third_one_head27 width rows hc b hb hw15 hcode hmem")));
 add("filtered_exact_prior_call",norm(own("caps_gate_filtered_code_one_endpoint36").body).includes(norm("caps_gate_filtered_code_one_head27 width rows hc b hb hw15 hcode hcover")));
 add("Fresh_alternative_retained",norm(own("caps_gate_filtered_code_one_endpoint36").type).includes(norm("PrefixTreeMembership.members (Terminal22Selected16Fresh.forcedTree 22 1) ∨")));
 add("all_actual_base_same",api.own.filter(r=>r.name.startsWith("caps_")).every(r=>r.type.includes("(b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)")));
 add("no_new_h27_h36_assumption",api.own.filter(r=>r.name.startsWith("caps_")).every(r=>!/\(h(?:27|36)\s*:/.test(r.type)));
 const printNames=[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),expected=[...Array.from({length:9},(_,i)=>"step"+(27+i)),"endpoint_fifth","caps_head27_to36","caps_head27_fifth36","caps_pending_third_one_endpoint36","caps_gate_filtered_code_one_endpoint36"];
 add("14_exact_prints",eq(printNames,expected));
 add("no_admission_native_eval_or_reserved_prefix",!/\b(sorry|admit|native_decide|unsafe|axiom|prefix)\b/.test(src.replace(/^#print axioms .+$/gm,"")));
 add("no_cap_existence_or_exclusion",api.own.every(r=>!/\bFalse\b|\bConstruction\b|∃ width/.test(r.type)));
 return{schema:"p196-code1-third-through36-independent-comparison-v1",status:checks.every(x=>x.pass)?"ALL_STATIC_SOURCE_API_SAVED_BRANCH_CHECKS_PASS":"CHECKS_FAILED",counts:{checks:checks.length,failed:checks.filter(x=>!x.pass).length,own:25,called:14,prints:14,full_sources:input.documents.length,saved_branches:126,actual_transports:9},checks,failures:checks.filter(x=>!x.pass),complete_own:api.own,complete_called:api.called,literal_layers:literalLayers,source:input.source.pin,data:input.data.pin,qualification:{source_or_native_invocations:0,normalization_or_transition_evaluations:0,saved_targets_compared_only:true,existing_proofs_replayed:false}};
}
