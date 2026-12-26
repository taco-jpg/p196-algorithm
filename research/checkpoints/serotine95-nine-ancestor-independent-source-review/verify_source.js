function nineContext(input,pin){
 const c=input.config,s=input.source.content,a=input.audit.content,b=input.accepted_seven_source.content,f=input.foundation.content,checks=[];
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const add=(name,ok,detail=null)=>checks.push({name,status:ok?"PASS":"FAIL",detail});
 const equalPin=(x,y)=>x.bytes===y.bytes&&x.sha256===y.sha256&&x.git_blob===(y.git_blob||y.git_blob_sha1);
 const block=(text,start,end)=>{const i=text.indexOf(start),j=text.indexOf(end,i);if(i<0||j<i)throw Error("missing source boundary: "+start);return text.slice(i,j);};
 const declarations=[...s.matchAll(/^(private )?(def|theorem) ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1],start:m.index}));
 const decl=name=>{const j=declarations.findIndex(x=>x.name===name);if(j<0)throw Error("declaration absent: "+name);return s.slice(declarations[j].start,j+1<declarations.length?declarations[j+1].start:s.length);};
 return {c,s,a,b,f,checks,eq,add,equalPin,block,declarations,decl};
}
function checkNineEnvelope(input,pin){
 const {c,s,a,b,f,checks,eq,add,equalPin,declarations}=nineContext(input,pin);
 add("current_source_exact_all_three_pins",equalPin(pin(s),c.expected_source)&&input.source.sha===c.expected_source.git_blob);
 add("current_audit_exact_all_three_pins",equalPin(pin(a),c.expected_audit)&&input.audit.sha===c.expected_audit.git_blob);
 const fb={bytes:218799,git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2",sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"};
 const sb={bytes:29328,git_blob:"dcfc788fd9de0b547e2f1ec11be798f39e4124ea",sha256:"5f92ad33c1388d091b40fdd1e37797a60e6cb1f093523708f5abcb734295cd15"};
 add("accepted_foundation_exact_all_three_pins",equalPin(pin(f),fb)&&input.foundation.sha===fb.git_blob);
 add("accepted_seven_source_exact_all_three_pins",equalPin(pin(b),sb)&&input.accepted_seven_source.sha===sb.git_blob);
 const imports=x=>[...x.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]);
 add("one_direct_foundation_import",eq(imports(s),["P196.Foundations.LychrelDigitSums"]));
 add("one_direct_current_module_audit_import",eq(imports(a),[c.module]));
 const options=x=>[...x.matchAll(/^set_option ([^\n]+)$/gm)].map(m=>m[1]);
 const expectedOptions=["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"];
 add("source_audit_resource_options_exact",eq(options(s),expectedOptions)&&eq(options(a),expectedOptions));
 add("resource_options_accepted_pattern_unchanged",eq(options(s),options(b)));
 add("current_namespace_exact",s.includes("\nnamespace "+c.module+"\n")&&s.endsWith("end "+c.module+"\n"));
 add("only_four_public_theorems",eq(declarations.filter(x=>x.kind==="theorem"&&!x.private).map(x=>c.module+"."+x.name),c.endpoints));
 add("only_two_public_data_definitions",eq(declarations.filter(x=>x.kind==="def"&&!x.private).map(x=>x.name),["initialColumns","initialDigits"]));
 add("source_audit_no_holes_new_axioms_or_unsafe_execution",![s,a].some(x=>/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/.test(x)));
 add("no_new_trust_or_command_channels",![s,a].some(x=>/^\s*(?:opaque|constant|axioms|partial|noncomputable|macro|elab|run_cmd|#eval|#reduce|#check)\b/m.test(x)));
 add("no_disabled_linter_or_heartbeat_override",![s,a].some(x=>/set_option\s+(?:linter|debug|trace)|maxHeartbeats\s+0\b|maxRecDepth\s+0\b/.test(x)));
 const axioms=x=>[...x.matchAll(/^#print axioms (\S+)\s*$/gm)].map(m=>m[1]);
 add("source_full_four_axiom_prints",eq(axioms(s),c.endpoints));
 add("audit_full_four_axiom_prints",eq(axioms(a),c.endpoints));
 add("no_original196_orbit_claim",!/\borbit\s+196\b/.test(s)&&!/\borbit\s+196\b/.test(a));
 add("no_Seven_module_or_private_tail_reference",!s.includes("SevenAncestorSeventeenResidueZeroWitness"));
 const natApis=[...new Set([...s.matchAll(/\bNat\.[A-Za-z0-9_]+/g)].map(m=>m[0]))];
 add("all_qualified_Nat_APIs_already_used_in_accepted_Seven",eq(natApis,["Nat.le_refl","Nat.lt_of_lt_of_le","Nat.sub_le"])&&natApis.every(n=>b.includes(n)));
 return {checks,source_pin:pin(s),audit_pin:pin(a),source_axiom_commands:axioms(s),audit_axiom_commands:axioms(a)};
}
function checkNineTypesAndReuse(input,pin){
 const {c,s,a,b,checks,eq,add,equalPin,block,decl}=nineContext(input,pin),types={},raw={},expanded={};
 for(const m of s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const st=m.index+m[0].length,n=c.module+"."+m[1];raw[n]=s.slice(st,s.indexOf(":=",st));types[n]=raw[n].trim();}
 const examples=[...a.matchAll(/^example\b/gm)];
 for(const [j,m]of examples.entries()){const st=m.index+m[0].length;expanded[c.endpoints[j]]=a.slice(st,a.indexOf(":=",st)).trim();}
 add("four_expanded_audit_types_equal",examples.length===4&&eq(types,expanded));
 add("all_four_types_keep_leading_colon_zero_arguments",Object.values(types).length===4&&Object.values(types).every(t=>t.startsWith(":\n")));
 add("raw_type_byte_lengths",eq(Object.values(raw).map(t=>pin(t).bytes),[245,1317,293,1012]));
 add("trimmed_type_byte_lengths",eq(Object.values(types).map(t=>pin(t).bytes),[243,1315,291,1010]));
 add("each_audit_uses_exact_endpoint_without_extra_arguments",c.endpoints.every(n=>a.includes("  exact "+n+"\n\n#print axioms "+n+"\n")));
 const ap=block(s,"private def asColumns","private def row0"),ap0=block(b,"private def asColumns","private def row0");
 const hp=block(s,"private theorem next_state_congr","private theorem initial_admissible"),hp0=block(b,"private theorem next_state_congr","private theorem initial_admissible");
 add("asColumns_byte_identical_accepted_source",ap===ap0);
 add("three_generic_helpers_byte_identical_accepted_source",hp===hp0);
 const q=types[c.endpoints[1]],pal=types[c.endpoints[2]],ct=types[c.endpoints[3]];
 add("canonical_exact_seed_and_residues",types[c.endpoints[0]]===(":\n    Canonical 6493499143999954074010003600300 initialDigits 31 ∧\n      (∀ i : Fin 31, columnSum initialDigits 31 i.val = initialColumns i.val) ∧\n      6493499143999954074010003600300 % 11 = 0 ∧ 6493499143999954074010003600300 % 9 = 4"));
 add("full_Q_public_uses_literal_list_not_private_row",q.includes("(∀ i : Fin 34,")&&q.includes("([7, 4, 9, 9, 9, 1, 9, 9, 9, 17, 9, 8, 1, 10, 10, 12, 16, 16, 12, 10, 10, 1, 8, 9, 17, 9, 9, 9, 1, 9, 9, 9, 4, 7] : List Nat)")&&!Object.values(types).some(x=>/\brow\d+\b/.test(x)));
 add("window_same_initial_function_and_width",!q.includes("iterPairs f")&&[...q.matchAll(/iterPairs /g)].length>0&&[...q.matchAll(/iterPairs ([^\n]*)/g)].every(m=>m[1].startsWith("initialColumns 31 ")));
 add("window_exact_times_widths_and_upper_cut",q.includes("(iterPairs initialColumns 31 9).1 = 34")&&q.includes("((iterPairs initialColumns 31 9).1 - 6) = 1")&&q.includes("(iterPairs initialColumns 31 18).1 = 37"));
 add("first_palindrome_type_exact",pal===(":\n    Lychrel196.orbit 6493499143999954074010003600300 19 = 8803990359319998968698999139530993088 ∧\n    Lychrel196.Palindrome (Lychrel196.orbit 6493499143999954074010003600300 19) ∧\n      (∀ k : Fin 19, ¬ Lychrel196.Palindrome (Lychrel196.orbit 6493499143999954074010003600300 k.val))"));
 add("universal_counterstatement_internal_hypotheses_only",ct.startsWith(":\n    ¬ (∀ (n : Nat) (d f : Nat → Nat) (L : Nat), Canonical n d L →")&&ct.endsWith("¬ (∀ i, i < (iterPairs f L 18).1 → (iterPairs f L 18).2 i ≤ 9))"));
 const counter=decl("nine_predecessors_and_residues_do_not_exclude_forward_terminal");
 add("counterproof_uses_current_public_witness_and_all_window_fields",counter.includes("rcases residue_zero_ancestor_numeral_realizes_columns with ⟨hcanonical, hfold, hmod11, hmod9⟩")&&counter.includes("⟨ha, hincoming, _hwidth9, _hfullrow9, hprefix, hupper, hclock, hheads, _hwidth18, hterminal⟩")&&counter.includes("exact hall 6493499143999954074010003600300 initialDigits initialColumns 31\n    hcanonical hfold hmod11 hmod9 ha hincoming hprefix hupper hclock hheads hterminal"));
 return {checks,full_public_types:types,full_expanded_types:expanded,raw_public_types:raw,type_pins:c.endpoints.map(endpoint=>({endpoint,raw:pin(raw[endpoint]),trimmed:pin(types[endpoint])})),reused_asColumns:{...pin(ap),body:ap},reused_helpers:{...pin(hp),body:hp}};
}
function checkNineFixedWitness(input,pin){
 const {c,s,checks,eq,add,decl,declarations}=nineContext(input,pin),spec=JSON.parse(input.root_spec.content),orbit=JSON.parse(input.root_orbit.content);
 const digits=n=>Array.from(n.toString()).reverse().map(Number);
 const folded=d=>d.map((x,i)=>x+d[d.length-1-i]);
 const rev=n=>BigInt(Array.from(n.toString()).reverse().join(""));
 const next=q=>{const carry=[0],out=[];for(let i=0;i<q.length;i++){out.push((q[i]+carry[i])%10);carry.push(Math.floor((q[i]+carry[i])/10));}const g=carry[q.length];const outExtended=g===0?out:out.concat(g);return {carry,output_digits:outExtended,next_width:outExtended.length,growth:g,next_row:folded(outExtended)};};
 const literalList=body=>{const m=body.match(/\[[0-9,\s]+\]/);if(!m)throw Error("literal list missing");return JSON.parse(m[0]);};
 const rows=Array.from({length:19},(_,t)=>literalList(decl("row"+t))),initial=literalList(decl("initialDigits"));
 const nums=orbit.orbit.map(BigInt),steps=[],certificates=[];
 add("root_spec_and_orbit_seed_equal_literal",spec.seed===orbit.seed&&spec.seed==="6493499143999954074010003600300");
 add("exact_twenty_numeric_entries_and_twenty_root_rows",nums.length===20&&orbit.rows.length===20&&orbit.growth.length===20);
 add("nineteen_private_literal_rows_only",eq(declarations.filter(x=>/^row\d+$/.test(x.name)).map(x=>x.name),Array.from({length:19},(_,i)=>"row"+i)));
 add("initialColumns_binds_row0",decl("initialColumns").trim()==="def initialColumns : Nat → Nat := asColumns row0");
 add("initialDigits_actual_decimal_split",eq(initial,digits(nums[0]))&&eq(initial,orbit.digits));
 add("canonical_initial_word_positive_bounded_leading_nonzero",initial.length===31&&initial.every(x=>Number.isInteger(x)&&x>=0&&x<=9)&&initial[30]===6&&initial[30]!==0);
 add("canonical_initial_value_exact",initial.reduce((v,d,i)=>v+BigInt(d)*(10n**BigInt(i)),0n)===nums[0]);
 add("canonical_initial_folded_word",eq(folded(initial),rows[0]));
 add("initial_admissible_all_finite_conditions",rows[0].length===31&&rows[0][0]>0&&rows[0].every((q,i)=>q>=0&&q<=18&&q===rows[0][30-i]&&(i!==30-i||q%2===0)));
 add("initial_residues_actual_BigInt",nums[0]%11n===0n&&nums[0]%9n===4n&&spec.mod11===0&&spec.mod9===4);
 for(let t=0;t<20;t++){
  const d=digits(nums[t]),q=folded(d),cr=next(q);
  add("numeric_digit_folded_row_"+t,eq(q,orbit.rows[t])&&(t===19||eq(q,rows[t])));
  add("palindrome_status_"+t,(nums[t]===rev(nums[t]))===(t===19));
  add("numeric_width_and_growth_"+t,d.length===orbit.rows[t].length&&cr.growth===orbit.growth[t]&&(cr.growth===0||cr.growth===1));
  if(t<19){
   add("direct_reversal_addition_"+t,nums[t]+rev(nums[t])===nums[t+1]);
   add("exact_folded_transition_"+t,eq(cr.next_row,orbit.rows[t+1])&&cr.next_width===digits(nums[t+1]).length&&eq(cr.output_digits,digits(nums[t+1])));
   certificates.push({time:t,width:q.length,carry:cr.carry,output_digits:cr.output_digits,next_width:cr.next_width,growth:cr.growth});
   const m=decl("numeric_step"+t).match(/Lychrel196\.step (\d+) = (\d+) := by decide/);
   add("source_numeric_step_"+t,!!m&&m[1]===nums[t].toString()&&m[2]===nums[t+1].toString());
   steps.push({index:t,input:nums[t].toString(),reversed:rev(nums[t]).toString(),output:nums[t+1].toString()});
  }
 }
 for(let t=0;t<18;t++){
  const body=decl("step"+t).trim();
  const expected="private theorem step"+t+" :\n    nextWidth (asColumns row"+t+") row"+t+".length = row"+(t+1)+".length ∧\n      (∀ i : Fin row"+(t+1)+".length,\n        nextColumns (asColumns row"+t+") row"+t+".length i.val =\n          asColumns row"+(t+1)+" i.val) := by decide";
  add("source_closed_folded_transition_"+t,body===expected);
 }
 for(let t=0;t<20;t++){
  const body=decl("numeric_orbit"+t).trim(),m=body.match(/Lychrel196\.orbit (\d+) (\d+) = (\d+) :=/);
  const expectedProof=t===0?":= rfl":":= by\n  change Lychrel196.step (Lychrel196.orbit "+spec.seed+" "+(t-1)+") = "+orbit.orbit[t]+"\n  rw [numeric_orbit"+(t-1)+"]\n  exact numeric_step"+(t-1);
  add("source_numeric_orbit_binding_"+t,!!m&&m[1]===spec.seed&&Number(m[2])===t&&m[3]===orbit.orbit[t]&&body.endsWith(expectedProof));
 }
 const incoming=[0,1,0,0,1,0,0,1,0],future=[0,1,0,1,0,0,1,0,0],head0=[7,14,5,11,2,5,11],head1=[4,8,13,7,9,9,9],prefix=[7,4,9,9,9,1,9,9,9,17,9];
 add("incoming_nine_carries_exact",eq(orbit.growth.slice(0,9),incoming)&&eq(spec.incoming_growth,incoming));
 add("future_nine_carries_exact",eq(orbit.growth.slice(9,18),future)&&eq(spec.future_growth,future));
 add("distinguished_full_Q_width_and_time_exact",spec.distinguished_step===9&&spec.distinguished_width===34&&rows[9].length===34&&eq(rows[9],spec.distinguished_row));
 add("distinguished_retained_prefix_exact",eq(rows[9].slice(0,11),prefix)&&eq(spec.distinguished_prefix,prefix));
 add("same_upper_sixth_carry_exact",next(rows[9]).carry[rows[9].length-6]===1&&spec.upper_sixth_carry===1);
 add("seven_head_pairs_exact",eq(rows.slice(9,16).map(r=>r[0]),head0)&&eq(rows.slice(9,16).map(r=>r[1]),head1)&&eq(spec.head0,head0)&&eq(spec.head1,head1));
 add("terminal_full_low_row_exact",spec.terminal_low_step===18&&spec.terminal_low_width===37&&rows[18].length===37&&rows[18].every(x=>x<=9));
 add("first_palindrome_literal_and_index_exact",spec.first_palindrome_step===19&&spec.first_palindrome===nums[19].toString()&&orbit.firstPalindrome===19&&spec.first_palindrome==="8803990359319998968698999139530993088");
 const w=decl("nine_predecessor_nine_step_window"),p=decl("numeric_first_palindrome_at_nineteen");
 add("all_eighteen_state_advance_bindings",Array.from({length:18},(_,t)=>"have h"+(t+1)+" := advance initialColumns 31 "+t+" row"+t+" row"+(t+1)+" h"+t+" step"+t).every(x=>w.includes(x)));
 add("all_eighteen_carry_bindings",Array.from({length:18},(_,t)=>"(carry_of_state initialColumns 31 "+t+" row"+t+" h"+t+").trans (by decide)").every(x=>w.includes(x)));
 add("full_row_uses_same_state_bounded_equality",w.includes("exact h9.2 i.val i.isLt")&&w.includes("(h9.2 i.val (Nat.lt_of_lt_of_le i.isLt"));
 add("upper_cut_uses_bounded_carry_congruence",w.includes("carry_congr_upto (iterPairs initialColumns 31 9).2")&&w.includes("row9.length h9.2 (row9.length - 6)")&&w.includes("(Nat.sub_le row9.length 6)"));
 add("terminal_bounded_row18_proof",w.includes("have hsmall : ∀ j : Fin 37, asColumns row18 j.val ≤ 9 := by decide")&&w.includes("exact hsmall ⟨i, hfit⟩"));
 add("first_palindrome_all_nineteen_earlier_cases",Array.from({length:19},(_,k)=>"rw [hk"+k+", numeric_orbit"+k+"]\n      decide").every(x=>p.includes(x)));
 add("first_palindrome_final_value_and_status",p.includes("refine ⟨numeric_orbit19, ?_, ?_⟩")&&p.includes("rw [numeric_orbit19]\n    decide"));
 return {checks,steps,certificates,source_rows:rows,initial_digits:initial,first_palindrome:nums[19].toString(),source_folded_transitions:18,source_numeric_transitions:19,source_orbit_bindings:20,additional_diagnostic_folded_transition:18,search_executions:0,native_executions:0};
}
function checkNineDocumentation(input,pin,types,numeric){
 const {c,s,a,b,f,checks,eq,add,equalPin}=nineContext(input,pin),docs=input.docs;
 const J=n=>JSON.parse(docs[n].content),api=J("API_BINDINGS.json"),reuse=J("REUSE_RECORD.json"),prov=J("PROVENANCE.json"),gen=J("GENERATOR_INPUT_MANIFEST.json"),receipt=J("PUBLICATION_READBACK.json"),author=J("AUTHOR_CHECKS.json"),numerical=J("NUMERICAL_BINDINGS.json"),rows=J("ROW_CERTIFICATES.json");
 for(const [name,record]of Object.entries(docs))add("full_document_bytes_authenticated_"+name,pin(record.content).git_blob===record.sha);
 add("source_pair_git_parent_exact",input.pair_git.sha===c.pair&&eq(input.pair_git.parents.map(p=>p.sha),[c.root_commit]));
 const files=input.pair_delta.files;
 add("pair_git_delta_only_two_added_source_files",input.pair_delta.ahead_by===1&&input.pair_delta.behind_by===0&&files.length===2&&eq(files.map(f=>f.filename).sort(),[c.source_path,c.audit_path].sort())&&files.every(f=>f.status==="added"&&f.sha===(f.filename===c.source_path?pin(s).git_blob:pin(a).git_blob)));
 const df=input.author_delta.files;
 add("author_final_only_ten_added_document_files",input.author_delta.ahead_by===2&&input.author_delta.behind_by===0&&df.length===10&&eq(df.map(f=>f.filename).sort(),Object.keys(docs).map(n=>c.author_prefix+"/"+n).sort())&&df.every(f=>f.status==="added"&&docs[f.filename.slice(c.author_prefix.length+1)].sha===f.sha));
 add("final_receipt_only_one_added_path",input.author_receipt_delta.ahead_by===1&&input.author_receipt_delta.files.length===1&&input.author_receipt_delta.files[0].filename===c.author_prefix+"/PUBLICATION_READBACK.json"&&input.author_receipt_delta.files[0].status==="added"&&input.author_receipt_delta.files[0].sha===docs["PUBLICATION_READBACK.json"].sha);
 add("API_source_and_audit_exact_origins",api.paired_commit===c.pair&&api.source.commit===c.pair&&api.audit.commit===c.pair&&api.source.path===c.source_path&&api.audit.path===c.audit_path&&equalPin(pin(s),api.source)&&equalPin(pin(a),api.audit));
 add("API_current_module_and_imports",api.module===c.module&&eq(api.imports,["P196.Foundations.LychrelDigitSums"])&&eq(api.endpoints,c.endpoints));
 add("API_all_full_type_maps_actual",eq(api.full_public_types,types.full_public_types)&&eq(api.full_expanded_types,types.full_expanded_types)&&eq(api.full_expanded_audit_types,types.full_expanded_types)&&c.endpoints.every(n=>api.raw_public_types[n]+" "===types.raw_public_types[n]));
 add("API_zero_arguments_and_expanded_audit_flag",eq(api.public_argument_counts,Object.fromEntries(c.endpoints.map(n=>[n,0])))&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("API_source_audit_axiom_commands_exact",eq(api.source_axiom_commands,c.endpoints)&&eq(api.audit_axiom_commands,c.endpoints));
 add("API_whole_imported_audit_exact",api.whole_imported_audit===a);
 add("API_no_native_acceptance",api.native_acceptance===false&&api.status==="SOURCE_ONLY_NATIVE_PENDING");
 add("reuse_source_and_accepted_baseline_pins",equalPin(pin(s),reuse.source)&&reuse.source.commit===c.pair&&equalPin(pin(b),reuse.baseline)&&reuse.baseline.commit==="57f92f54cea7b533ec6e1656e6be9165a8e10431");
 add("reuse_actual_asColumns_and_helper_bytes",reuse.exact_asColumns.body===types.reused_asColumns.body&&reuse.exact_generic_helpers.body===types.reused_helpers.body&&equalPin(types.reused_asColumns,reuse.exact_asColumns)&&equalPin(types.reused_helpers,reuse.exact_generic_helpers));
 add("reuse_no_tail_join_or_Seven_import",reuse.no_accepted_tail_join===true&&reuse.no_Seven_module_import===true&&reuse.native_acceptance===false);
 add("root_specification_actual_pins_and_origin",equalPin(pin(input.root_spec.content),prov.mathematical_inputs.specification)&&prov.mathematical_inputs.specification.commit===c.root_commit&&prov.mathematical_inputs.specification.path===c.root_prefix+"/SPECIFICATION.json");
 add("root_orbit_actual_pins_and_origin",equalPin(pin(input.root_orbit.content),prov.mathematical_inputs.exact_orbit)&&prov.mathematical_inputs.exact_orbit.commit===c.root_commit&&prov.mathematical_inputs.exact_orbit.path===c.root_prefix+"/EXACT_ORBIT.json");
 add("provenance_all_source_dependency_pins_actual",equalPin(pin(s),prov.source)&&equalPin(pin(a),prov.audit)&&equalPin(pin(b),prov.generic_helper_source)&&equalPin(pin(f),prov.foundation));
 add("provenance_scope_and_native_status",prov.status==="SOURCE_ONLY_NATIVE_PENDING"&&prov.native_calls===0&&prov.original_terminal_requests===0&&prov.original_artifact_requests===0&&prov.original196_attachment===false&&prov.P196_status==="UNDECIDED");
 add("author_static_summary_honest_not_fresh_reviewer_claim",author.checks.length===77&&author.checks_passed===77&&author.checks_failed===0&&author.checks.every(x=>x.pass===true)&&author.native_acceptance===false&&author.native_executions===0);
 add("author_fixed_numeric_summary_honest",numerical.checks.length===110&&numerical.checks_passed===110&&numerical.checks_failed===0&&numerical.checks.every(x=>x.pass===true)&&numerical.native_executions===0&&numerical.search_reexecutions===0);
 add("nineteen_actual_row_certificates_recomputed",eq(rows.certificates,numeric.certificates));
 add("diagnostic_extra_folded_transition_not_Lean_claim",rows.lean_folded_transition_indices==="0..17"&&rows.lean_numeric_transition_indices==="0..18"&&rows.extra_diagnostic_folded_transition18.includes("mathematical check only"));
 add("generator_inputs_outputs_all_actual",equalPin(pin(input.root_spec.content),gen.inputs.specification)&&equalPin(pin(input.root_orbit.content),gen.inputs.exactOrbit)&&equalPin(pin(b),gen.inputs.baselineSource)&&equalPin(pin(s),gen.output_source)&&equalPin(pin(a),gen.output_audit)&&equalPin(pin(docs["generate_nine_witness.js"].content),gen.generator));
 add("generator_full_type_map_actual",eq(Object.keys(gen.public_types),c.endpoints)&&c.endpoints.every(n=>gen.public_types[n].type===types.full_public_types[n]&&equalPin(pin(types.full_public_types[n]),gen.public_types[n])));
 const build=new Function(docs["generate_nine_witness.js"].content+"\nreturn buildNineWitness;")(),generated=build(JSON.parse(input.root_spec.content),JSON.parse(input.root_orbit.content),b);
 add("actual_generator_reconstructs_source_and_audit_bytes",generated.source===s&&generated.audit===a);
 const records=new Map([[c.source_path,input.source],[c.audit_path,input.audit],...Object.entries(docs).map(([n,r])=>[c.author_prefix+"/"+n,r])]);
 add("receipt_has_eleven_actual_pre_receipt_readbacks",receipt.full_readbacks.length===11&&new Set(receipt.full_readbacks.map(x=>x.path)).size===11&&receipt.full_readbacks.every(x=>records.has(x.path)&&equalPin(pin(records.get(x.path).content),x)&&records.get(x.path).sha===x.returned_git_blob&&x.full_readback===true));
 add("receipt_source_origins_and_documentary_origins",receipt.paired_commit===c.pair&&receipt.documentary_commit==="8df7e67d163c2ad431ce80f3b992f62ff8817ef4"&&receipt.full_readbacks.every(x=>x.commit===([c.source_path,c.audit_path].includes(x.path)?c.pair:receipt.documentary_commit)));
 const union=[...input.pair_delta.files,...df.filter(f=>!f.filename.endsWith("/PUBLICATION_READBACK.json"))].map(f=>({path:f.filename,status:f.status})).sort((x,y)=>x.path.localeCompare(y.path));
 add("receipt_exact_diff_matches_actual_Git_union",eq(receipt.exact_diff.slice().sort((x,y)=>x.path.localeCompare(y.path)),union));
 add("receipt_honest_pending_status_and_zero_original_calls",receipt.native_acceptance===false&&receipt.native_executions===0&&receipt.original_terminal_requests===0&&receipt.original_payload_requests===0&&receipt.inverse_search_repetitions===0);
 return {checks,source_generator_executions:1,native_executions:0,search_executions:0,document_pins:Object.fromEntries(Object.entries(docs).map(([n,r])=>[n,pin(r.content)]))};
}
function verifyNineReview(input,pin){
 const envelope=checkNineEnvelope(input,pin),types=checkNineTypesAndReuse(input,pin),numeric=checkNineFixedWitness(input,pin),documentation=checkNineDocumentation(input,pin,types,numeric);
 const checks=[...envelope.checks,...types.checks,...numeric.checks,...documentation.checks];
 return {schema:"p196-nine-ancestor-independent-executed-checks-v1",status:checks.every(c=>c.status==="PASS")?"EXECUTED_SOURCE_NUMERIC_AND_DOCUMENT_CHECKS_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(c=>c.status==="PASS").length,checks_failed:checks.filter(c=>c.status!=="PASS").length,checks,envelope,types,numeric,documentation,native_executions:0,original_log_requests:0,original_artifact_requests:0,inverse_search_executions:0,source_generator_executions_in_this_invocation:1,accepted_proof_reexecutions:0};
}
