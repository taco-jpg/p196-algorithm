const A=ctx.author,R=ctx.references,H=ctx.hash,observations=[],failures=[];
const fp=s=>H.fingerprint(s),canon=x=>JSON.stringify(x),record=(id,pass,evidence={})=>{const q={id,pass:!!pass,evidence};observations.push(q);if(!q.pass)failures.push(q);return q.pass;};
const pin=(id,raw,p)=>record(id,["bytes","sha256","git_blob_sha1"].every(k=>fp(raw)[k]===p[k]),{expected:p,actual:fp(raw)});
const U=new Function(A["TYPE_UTILITIES.js"]+"; return {decls,telescope,leanTypeAST,eraseScopedLiteralLets};")();
const makeStrict=new Function(A["STRICT_TYPE_UTILITIES.js"]+"; return makeStrictReview;")();
const src=U.decls(A["SOURCE.lean"]),aud=U.decls(A["AUDIT.lean"]),templates=U.decls(A["LITERAL_DEFINITIONS.lean.txt"]),refs=Object.fromEntries(Object.entries(R).map(([p,s])=>[p,U.decls(s)]));
const S=makeStrict(U,templates),byName=(rows,n)=>{const d=rows.find(x=>x.name===n);if(!d)throw Error("Missing declaration "+n);return d;};
const pub=src.filter(x=>x.kind==="theorem"&&!x.private),literal=aud.filter(x=>x.kind==="theorem");
for(const x of ctx.memberChecks)record("whole_author_member:"+x.path,x.pass,{actual:x.actual,expected:x.expected});
const descriptor=JSON.parse(A["SOURCE_DESCRIPTOR.json"]);
pin("whole_current_source",A["SOURCE.lean"],descriptor.source);pin("whole_full_audit",A["AUDIT.lean"],descriptor.audit);
record("source_only_and_single_parent",descriptor.status==="SOURCE_ONLY_UNCOMPILED_GENUINE_REVIEW_PENDING"&&A["SOURCE.lean"].split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import OneEightLow111FourLowerFiniteExit",{status:descriptor.status});
record("three_public_endpoints_full_literals",pub.length===3&&literal.length===3&&descriptor.source_queries===6&&descriptor.audit_queries===6,{public:pub.map(x=>x.name),literal:literal.map(x=>x.name)});
record("all17_original_inlets",pub.every(x=>U.telescope(x.header).args.length===17)&&literal.every(x=>U.telescope(x.header).args.length===17),{source_arities:pub.map(x=>U.telescope(x.header).args.length),audit_arities:literal.map(x=>U.telescope(x.header).args.length)});
record("no_axiom_sorry_or_option_disable",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(A["SOURCE.lean"]+A["AUDIT.lean"])&&!/set_option\s+(?:linter\.[\w.]+|warningAsError)\s+false/.test(A["SOURCE.lean"]+A["AUDIT.lean"]),{native_not_executed:true});
record("strict_explicit_options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"].every(s=>A["SOURCE.lean"].includes(s)&&A["AUDIT.lean"].includes(s)),{options_unchanged_native_uncompiled:true});
const projectDefs=[...src.filter(x=>x.kind==="def"),...Object.values(refs).flat().filter(x=>x.kind==="def")];
record("25_exact_definition_templates",templates.length===25,{count:templates.length});
for(const t of templates){const actual=projectDefs.find(d=>d.name===t.name);record("definition_whole_exact:"+t.name,!!actual&&t.block.trim()===actual.block.trim(),{template:fp(t.block),actual:actual?fp(actual.block):null});}
const sourceCommands=pub.flatMap(d=>["#check "+d.name,"#print axioms "+d.name]),auditCommands=pub.flatMap(d=>["#check literal_"+d.name,"#print axioms literal_"+d.name]);
record("source_all6_queries",canon(A["SOURCE.lean"].split("\n").filter(x=>/^#/.test(x)))===canon(sourceCommands),{commands:sourceCommands});
record("audit_all6_queries",canon(A["AUDIT.lean"].split("\n").filter(x=>/^#/.test(x)))===canon(auditCommands),{commands:auditCommands});
const interfaces=JSON.parse(A["PUBLIC_INTERFACES.json"]),typeResults=[];
for(const d of pub){const l=byName(literal,"literal_"+d.name),p=S.binders(d.header),q=S.binders(l.header);
 record("same_named_binders:"+d.name,canon(p.args)===canon(q.args),{arguments:p.args});
 record("same_group_shape:"+d.name,p.groups.length===q.groups.length&&p.groups.every((g,i)=>canon(g.names)===canon(q.groups[i].names)&&g.delimiter===q.groups[i].delimiter),{groups:p.groups.length});
 for(let i=0;i<p.groups.length;i++){const cmp=S.compare(p.groups[i].type,q.groups[i].type);record("full_binder_type:"+d.name+":"+i,cmp.pass,{names:p.groups[i].names,source_type:p.groups[i].type,literal_type:q.groups[i].type});}
 const cmp=S.compare(p.result,q.result);typeResults.push({name:d.name,...cmp});record("complete_result_AST:"+d.name,cmp.pass,{source_ast:fp(canon(cmp.source_ast)),literal_ast:fp(canon(cmp.literal_ast)),expanded_names:[...new Set(cmp.source_expansions)],source_expansion_count:cmp.source_expansions.length,literal_expansion_count:cmp.literal_expansions.length});
 record("literal_exact17_application:"+d.name,l.body.trim().replace(/\s+/g," ")==="by exact "+d.name+" "+p.args.join(" "),{literal_body:l.body.trim()});
 const api=interfaces.find(x=>x.name===d.name);record("published_interface:"+d.name,!!api&&api.arity===17&&canon(api.args)===canon(p.args)&&api.source_result===p.result,{interface_present:!!api});
}

const parent=refs["Parent242.lean"],parentPublic=byName(parent,"same_small_low110_four_six_eleven_lower_finite_exit"),parentB=S.binders(parentPublic.header);
for(const d of pub){const p=S.binders(d.header);record("original_first16_inputs:"+d.name,canon(p.args.slice(0,16))===canon(parentB.args.slice(0,16))&&p.groups.slice(0,-1).every((g,i)=>S.compare(g.type,parentB.groups[i].type).pass),{original_parent:parentPublic.name});}
record("original_wrapper_all17_inputs",pub[2].header.slice(pub[2].header.indexOf("\n"),pub[2].header.lastIndexOf(" :"))===parentPublic.header.slice(parentPublic.header.indexOf("\n"),parentPublic.header.lastIndexOf(" :")),{typed_fallback_checked_separately:true});
const pwrap=S.binders(pub[2].header);record("wrapper17_binders_exact",canon(pwrap.args)===canon(parentB.args)&&pwrap.groups.every((g,i)=>g.delimiter===parentB.groups[i].delimiter&&canon(g.names)===canon(parentB.groups[i].names)&&S.compare(g.type,parentB.groups[i].type).pass),{all_inputs:17});
const reuse=["row_bit","row_high","row_low","row_ng","room_after_nonhead","empty_strict_interval","fuel_decrease","next_le_of_ne","next_lt_of_ne"];
for(const n of reuse)record("exact_reused_helper_zero_new_credit:"+n,byName(src,n).block===byName(parent,n).block,{source:fp(byName(src,n).block),parent:fp(byName(parent,n).block)});
const rawAST=s=>U.leanTypeAST(U.eraseScopedLiteralLets(s)),astEqual=(a,b)=>canon(S.canonical(a))===canon(S.canonical(b)),ands=n=>n.op==="∧"?[n.left,...ands(n.right)]:[n];
const oldFinite=rawAST(byName(parent,"LowerFourFirstMatchedExit").body),newFinite=rawAST(byName(src,"LowerFourFirstMatchedExitWithBaseFourReturn").body);
const oldFields=ands(oldFinite.body),newFields=ands(newFinite.body);
record("same_lower_existential_finish",oldFinite.op==="∃"&&newFinite.op==="∃"&&canon(oldFinite.bind)===canon(newFinite.bind)&&oldFields.length===5&&newFields.length===6,{old_fields:oldFields.length,new_fields:newFields.length,witness:newFinite.bind});
for(let i=0;i<oldFields.length;i++)record("retained_lower_trace_field:"+i,astEqual(oldFields[i],newFields[i]),{parent_field_ast:fp(canon(oldFields[i])),current_field_ast:fp(canon(newFields[i]))});
record("new_guard_only_same_finish",astEqual(newFields[5],rawAST("U (finish+1)=14 → FourLowerBaseFourNextSupport P U W L (finish+1)")),{same_finish:true});
record("original_wrapper_result_recovered_by_projection",astEqual(rawAST(pwrap.result.replace("LowerFourFirstMatchedExitWithBaseFourReturn","LowerFourFirstMatchedExit")),rawAST(parentB.result)),{original_result:parentB.result});
const wrap=pub[2].body;
record("one_parent_call_same_witness_full_fields",wrap.split("same_small_low110_four_six_eleven_lower_finite_exit").length-1===1&&wrap.includes("⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit⟩")&&wrap.includes("⟨finish,afterStart,finishRoom,allFrames,laterNines,atExit,?_⟩")&&wrap.includes("previous.2 qFour uSix qEleven"),{new_parent_or_run_witness:false});
record("same_original_guard_tuple",pwrap.result.includes("L i=4 →")&&pwrap.result.includes("U (i+1)=6 →")&&pwrap.result.includes("L (i+1)=11 →")&&pwrap.result.includes("((i+1)+1)"),{guards_retained:true});
const upperExit=byName(src,"UpperFourMatchedExit").body;
record("terminal_or_strict_room_retained",upperExit.includes("(j+1<W ∨ W=j+1)")&&upperExit.includes("(W=j+1 → base=1 ∧ P j=10 ∧ U j=0)"),{terminal_matched1_not_excluded:true});
record("upper_exit_exact1_2_5_and_U0_1_4",upperExit.includes("(base=1 ∨ base=2 ∨ base=5)")&&upperExit.includes("U j+1=base")&&upperExit.includes("(U j=0 ∨ U j=1)")&&upperExit.includes("base=5 ∧ U j=4"),{matched_bases:[1,2,5],U_values:[0,1,4]});
const first=byName(src,"UpperFourFirstMatchedExit").body;
record("upper_first_exit_same_interval",first.includes("∃ finish,start≤finish ∧ finish+1<W")&&first.includes("∀ s,start≤s → s≤finish → UpperFourRunState P U W L s")&&first.includes("∀ s,start<s → s≤finish → U s=9")&&first.includes("UpperFourMatchedExit P U W L finish"),{finish_equals_start_allowed:true});
const finite=byName(src,"same_upper_four_low110_has_finite_matched_exit").body;
record("finite_fuel_and_internal_width",finite.includes("induction fuel with")&&finite.includes("fuel_decrease W start fuel frame.1 bounded")&&finite.includes("ih (start+1) nextBound nextFrame")&&finite.includes("⟨start,le_rfl,exit.1")&&finite.includes("exact finite (W-i) i (Nat.le_refl _) state"),{no_eventual_exit_premise:true});
const next=byName(src,"same_four_lower_base_four_next_support").body,step=byName(src,"upper_four_raw_step").body;
record("matched_and_upper_supplier_same_P_U",next.includes("same_matched_ancestor_phase_step P U W i 4")&&next.includes("hP room hGrowP hPU (by decide) matched")&&step.includes("same_upper_ancestor_phase_step P U W i hP room hGrowP hPU upper"),{same_ancestor:true});
record("rows_copied_before_destructuring",next.includes("have rowData := rows")&&step.includes("have rowData := rows")&&next.includes("⟨room,rows,?_⟩")&&step.includes("⟨room,rows,base"),{named_rows_not_consumed_before_reuse:true});
record("nonhead_room_internal",step.includes("have pNotHead : P i≠10 := by rw [upper.1]; decide")&&step.includes("room_after_nonhead P W i hP inside hP0 pNotHead"),{no_new_room_assumption:true});

const expected100="(u=9 ∧ t=0 ∧ a=1 ∧ r=1+b ∧ q=2+2*b+c) ∨ ((u=10 ∨ u=11) ∧ t+20=2*u+1+a ∧ r=2*t+1+b ∧ q+74=8*u+4*a+2*b+c) ∨ (u=14 ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=0 ∧ c=0)";
const expected000="((u=0 ∨ u=1) ∧ t=2*u+1+a ∧ r=2*t+1+b ∧ q=8*u+6+4*a+2*b+c) ∨ ((u=4 ∨ u=9) ∧ t=9 ∧ r=9 ∧ q=18 ∧ a=0 ∧ b=0 ∧ c=0)";
for(const [name,expected,expectedArity] of [["low110_high100_values",expected100,17],["low110_high000_values",expected000,16]]){const d=byName(src,name),p=U.telescope(d.header);record("scalar_exact_conclusion:"+name,S.compare(p.result,expected).pass,{arity:p.args.length,result:p.result});record("scalar_input_inventory:"+name,p.args.length===expectedArity,{args:p.args});record("closed_finite_scalar_proof:"+name,d.body.includes("rcases aa with rfl | rfl")&&d.body.includes("rcases bs with rfl | rfl")&&d.body.includes("rcases cc with rfl | rfl")&&d.body.includes("subst t r q")&&d.body.includes("first | omega | decide"),{no_scalar_suite_executed:true});}
const a100=S.binders(byName(src,"low110_high100_values").header),a000=S.binders(byName(src,"low110_high000_values").header);
for(const [name,p,high] of [["high100",a100,"1"],["high000",a000,"0"]]){const pairs=Object.fromEntries(p.groups.flatMap(g=>g.names.map(n=>[n,g.type])));for(const [n,expected] of Object.entries({ab:"a≤1",bb:"b≤1",cb:"c≤1",uh:"(u+a)/10="+high,th:"(t+b)/10=0",rh:"(r+c)/10=0",et:"t=(u+1)%10+(u+a)%10",er:"r=(t+1)%10+(t+b)%10",eq:"q=r%10+(r+c)%10"}))record("scalar_premise:"+name+":"+n,S.compare(pairs[n],expected).pass,{actual:pairs[n],expected});}
const rows=byName(src,"reflected_rows_from_ports").body;
record("actual_row_bits_and_emissions",["row_bit U L (L-(j+1))","row_bit T L (L-(j+1))","row_bit R L (L-(j+1))","row_high U L j hU inside","row_high T L j hT inside","row_high R L j hR inside","row_ng U L j hU inside hcU","row_ng T L j hT inside hcT","row_ng R L j hR inside hcR"].every(x=>rows.includes(x)),{all_actual_rows:true});
record("high100_call_premises_exact",next.includes("low110_high100_values (U j) (T j) (R j) (Q j) a b c")&&next.includes("(hU.2.2.1 j jL) ab bb cb highU highT highR et er eq"),{no_wrong_row_hypothesis:true});
record("high000_call_premises_exact",step.includes("low110_high000_values (U j) (T j) (R j) (Q j) a b c")&&step.includes("ab bb cb highU highT highR et er eq"),{no_wrong_row_hypothesis:true});
const matched=byName(refs["NineMatchedAncestorPorts.lean"],"Matched").body;
record("matched_exact_digit_and_carry_definition",S.compare(matched,"A i = base + 9 * carry A (V-i) ∧ carry A (i+1) = carry A (V-i)").pass,{no_sum_with_carry_reinterpretation:true});
const upper=byName(refs["ActualAncestorPhaseClosure.lean"],"UpperMismatch").body,lower=byName(refs["ActualAncestorPhaseClosure.lean"],"LowerMismatch").body;
record("upper_exact_low0_high1",S.compare(upper,"A i=9 ∧ carry A (i+1)=0 ∧ carry A (V-i)=1").pass,{actual_provider:true});
record("lower_exact_low1_high0",S.compare(lower,"A i=9 ∧ carry A (i+1)=1 ∧ carry A (V-i)=0").pass,{actual_provider:true});
const upperAPI=byName(refs["ActualAncestorPhaseClosure.lean"],"same_upper_ancestor_phase_step").header,matchedAPI=byName(refs["ActualAncestorPhaseClosure.lean"],"same_matched_ancestor_phase_step").header;
record("upper_provider_positive_bounded_matched_exit",upperAPI.includes("1 ≤ nextBase ∧ nextBase ≤ 9")&&upperAPI.includes("P (i + 1) + 1 = nextBase")&&upperAPI.includes("P (i + 1) = 9"),{source_pin:fp(R["ActualAncestorPhaseClosure.lean"])});
record("matched_provider_three_phases",matchedAPI.includes("P (i + 1) = base + nextBase")&&matchedAPI.includes("P (i + 1) + 1 = base")&&matchedAPI.includes("P (i + 1) = base + 10"),{source_pin:fp(R["ActualAncestorPhaseClosure.lean"])});
record("terminal_reflection_uses_original_head",step.includes("hP.2.2.2.1 j room")&&step.includes("have index : W-1-j=0 := by omega")&&step.includes("rw [index,hP0] at reflection")&&step.includes("exact ⟨by omega,reflection,by omega⟩"),{same_head_P0_10:true});
record("same_returned_matched4_entry",byName(src,"lower_exit_fourteen_entry").body.includes("have baseFour : base=4 := by omega")&&byName(src,"lower_exit_fourteen_entry").body.includes("Matched P W (finish+1) 4")&&wrap.includes("lower_exit_fourteen_entry P U W L finish atExit fourteen"),{same_finish_and_atExit:true});
record("no_new_parent_provider",A["AUDIT.lean"].split("\n").filter(l=>l.startsWith("import ")).join("\n")==="import OneEightLow111FourLowerBaseFourReturn"&&descriptor.supplier242==="ce794a52349bf91d520929232bfeb675c551c8cc"&&descriptor.supplier_status.includes("NOT_NATIVE_ADMITTED"),{parent_native_pending:true});
return {schema:"p196-cap243-independent-source-review-comparisons-v1",status:failures.length?"FINDINGS_RETAINED":"PASS_SOURCE_ONLY_NATIVE_REQUIRED",total:observations.length,passed:observations.length-failures.length,failed:failures.length,observations,failures,result_comparisons:typeResults.map(x=>({name:x.name,pass:x.pass,source_ast_pin:fp(canon(x.source_ast)),literal_ast_pin:fp(canon(x.literal_ast)),source_expansions:x.source_expansions,literal_expansions:x.literal_expansions})),execution:{native:0,provider:0,author88_suite:0,author33_scalar_enumeration:0,old_source_suite:0,environment_probe:0,ref_mutation:0}};
