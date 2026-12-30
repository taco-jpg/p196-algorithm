function reviewSource280(I,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),samePin=(a,b)=>a&&b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 for(const[k,v]of Object.entries(I))if(v.raw&&v.pin)check("whole_current_input:"+k,samePin(H.fingerprint(v.raw),v.pin));
 const D=I.types.doc,R=new Function(D.reader.text+";return makeTypeReader;")()(),norm=R.normalizer(D.definitions),plain=R.normalizer({});
 const sn="same_selected_five_four_nine_returns_zero_or_lower",ln="literal_"+sn,pn="same_selected_base_one_five_nonzero_next_ports";
 const S=R.declaration(I.source.raw,sn),A=R.declaration(I.audit.raw,ln),P=R.declaration(I.parent.raw,pn);
 const names=["P","U","W","L","finish","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","atExit"];
 check("source_original22",eq(S.groups.map(g=>g.name),names));check("literal_original22",eq(A.groups.map(g=>g.name),names));
 for(let i=0;i<22;i++){check("unchanged_input:"+names[i],eq(plain(S.groups[i].ast),plain(P.groups[i].ast)));check("literal_input:"+names[i],eq(norm(S.groups[i].ast),plain(A.groups[i].ast)));}
 check("whole_current273_result",S.resultAst[0]==="op"&&S.resultAst[1]==="∧"&&eq(norm(S.resultAst[2]),norm(P.resultAst)));
 check("complete_literal_result",eq(norm(S.resultAst),plain(A.resultAst)));
 const guard="P (finish+1)=1 → nextColumns (nextColumns (nextColumns U L) L) L (finish+1)=11 → U ((finish+1)+1)=9 → nextColumns (nextColumns (nextColumns U L) L) L ((((finish+1)+1)+1)+1)=15 → U (((((finish+1)+1)+1)+1)+1)=5 → nextColumns (nextColumns (nextColumns U L) L) L (((((finish+1)+1)+1)+1)+1)=4 → nextColumns (nextColumns (nextColumns U L) L) L ((((((finish+1)+1)+1)+1)+1)+1)=9 → FiveFourNineZeroOrLowerReturn P U W L finish";
 check("exact_original_same_guards",eq(norm(S.resultAst[3]),norm(R.parse(guard))));
 check("author_guard_source_match",eq(norm(R.parse(I.author_types.doc.new_guard)),norm(S.resultAst[3])));
 check("author_complete_guard_match",eq(plain(R.parse(I.author_types.doc.expanded_guard)),norm(S.resultAst[3])));
 check("exact_parent_call",S.body.includes("same_selected_base_one_five_nonzero_next_ports\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 check("literal_exact_application",A.body.replace(/\s+/g," ").trim()==="by exact P196.Research.OneEightLow111FiveFourNineZeroOrLowerReturn."+sn+" "+names.join(" "));
 for(const n of Object.keys(I.prior_types.doc.definitions).filter(n=>n!=="FiveThreeTwelveForcedFifteen"))check("exact_inherited_definition:"+n,eq(D.definitions[n],I.prior_types.doc.definitions[n]));
 const current=R.defFrom(I.source.raw,"FiveFourNineZeroOrLowerReturn");
 check("new_definition_parameters",eq(current.params,D.definitions.FiveFourNineZeroOrLowerReturn.params));check("new_definition_body",eq(current.ast,D.definitions.FiveFourNineZeroOrLowerReturn.ast));
 const used=new Set();function visit(a){if(!Array.isArray(a))return;if(a[0]==="id"&&D.definitions[a[1]]&&!used.has(a[1])){used.add(a[1]);visit(D.definitions[a[1]].ast);}for(const v of a)if(Array.isArray(v))visit(v);}
 S.groups.forEach(g=>visit(g.ast));visit(S.resultAst);
 check("map11_reached10",Object.keys(D.definitions).length===11&&used.size===10);check("only_unused_UpperMismatch",eq(Object.keys(D.definitions).filter(k=>!used.has(k)),["UpperMismatch"]));
 const clean=R.strip(I.source.raw),ac=R.strip(I.audit.raw);
 check("source_direct_imports",eq([...clean.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111BaseOneFiveNonzeroNextPortsCore","HeadTenTransientReflectedCarries"]));
 check("audit_direct_import",eq([...ac.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111FiveFourNineZeroOrLowerReturnCore"]));
 check("headten_namespace_open",clean.includes("open P196.Research.HeadTenTransientReflectedCarries"));
 check("source_single_endpoint",eq([...clean.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[sn]));check("audit_single_endpoint",eq([...ac.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[ln]));
 check("public_omega0",!/\bomega\b/.test(S.body));check("private_helpers22",[...clean.matchAll(/^private theorem /gm)].length===22);
 for(const[n,c]of [["source",clean],["audit",ac]]){check(n+":no_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(c));check(n+":options",eq([...c.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"]));}
 check("source_queries2",eq([...clean.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>[m[1],m[2]]),[["check",sn],["print axioms",sn]]));check("audit_queries2",eq([...ac.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>[m[1],m[2]]),[["check",ln],["print axioms",ln]]));
 function decl(raw,name){const m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(raw);if(!m)throw Error(name);const rest=raw.slice(m.index),n=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);return rest.slice(0,n?n.index:rest.length).trim();}
 for(const n of ["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended"]){check("exact_zero_credit276:"+n,decl(I.source.raw,n)===decl(I.copy_reference276.raw,n));check("same_current273_copy:"+n,decl(I.source.raw,n)===decl(I.parent.raw,n));}
 const proof={
 same_n:"let n := (((((finish+1)+1)+1)+1)+1)",same_j:"let j := n+1",same_k:"let k := j+1",same_l:"let l := k+1",
 actual_parent_state:"parent.2 pOne qEleven uNineBefore qFifteen uFive nonzero",
 current_q_guard:"change Q n=4 at qFour",next_q_guard:"change Q j=9 at qNine",
 selected_port:"four_nine_current (U j) (T j) (R j) a b c",
 selected_base5:"Nat.add_left_cancel (emissionJ.symm.trans (show U j=5+5 from uTen))",
 actual_low_U_k:"change carry U k=U j/10 at outU",actual_low_T_k:"change carry T k=(T j+1)/10 at outT",actual_low_R_k:"change carry R k=R j/10 at outR",
 high_U_k:"change a=(U k+ka)/10 at row",high_T_k:"change b=(T k+kb)/10 at row",high_R_k:"change c=(R k+kc)/10 at row",
 first_phase:"same_matched_ancestor_phase_step P U W j 5\n    hP kRoom hGrowP hPU (by decide) matchedFive",
 first_forced_scalar:"high111_low100_fourteen (U k) (T k) (R k) (Q k) ka kb kc",
 same_matched9:"Nat.add_left_cancel (emission.symm.trans (show U k=5+9 from kFourteen))",
 derived_first_room:"room_after_nonhead P W k hP kRoom hP0 kNotHead",
 high_U_l:"change ka=(U l+la)/10 at row",high_T_l:"change kb=(T l+lb)/10 at row",high_R_l:"change kc=(R l+lc)/10 at row",
 second_phase:"same_matched_ancestor_phase_step P U W k 9\n    hP lRoom hGrowP hPU (by decide) matchedNine",
 actual_B_admissibility:"NormalizationBridge.admissible_next Q L hQ",
 actual_C_admissibility:"NormalizationBridge.admissible_next B N hB",
 actual_B_j:"change B j=Q j%10+Q n+(Q j+d)/10 at bRowJ",
 actual_residue_j:"change B j%5=0 ∨ B j%5=1 ∨ B j%5=4 at residueJ",
 forced_B_j14:"four_nine_b d (B j) dBit",
 reflected_Q_k:"change d=(Q k+kd)/10 at row",
 actual_B_k:"change B k=(Q k+carry Q k)%10+(Q j+d)%10 at row",
 actual_B_l:"change B l=(Q l+carry Q l)%10+(Q k+kd)%10 at row",
 actual_carry_B_l:"simpa only [bKNine,kBLow,Nat.reduceAdd,Nat.reduceDiv] using row_low B k",
 smallness_supplier:"same_two_nongrowing_small_ports B N l hB lN hcB hcC\n    (hsmall l lN)",
 actual_smallness_carry:"smallPorts.2.2 lBLow",
 matched_zero:"normal_nine_zero (U l) next lBound emission",
 normal_exact_rows:"high011_low100_nine (T l) (R l) (Q l) la lb lc",
 lower_exact_U8:"lower_nine_eight (U l) emission",
 headten_exact13:"same_head_ten_lower_reflected_one P U W L l\n        hP hU hLW hGrowP hPU hP0 lRoom lower",
 lower_actual_rows:"lower_eight_rows (T l) (R l) (Q l) lb lc lbBit lcBit",
 lower_actual_residue:"lower_eight_small_support (Q l) (B l) lb lc\n        lbBit lcBit qForm lBRow lResidue",
 upper_exclusion:"upper_nineteen_impossible (U l) lBound emission",
 terminal_normal_exclusion:"matched_nonhead (P l) 0 (carry P (W-l)) (Or.inl rfl) normal.1.1",
 terminal_lower_value:"rw [lower.1.1]",
 derived_further_room:"room_after_nonhead P W l hP lRoom hP0 lNotHead",
 final_carry_tuple:"⟨kULow,kTLow,kRLow,lULow,lTLow,lRLow⟩"
 };
 for(const[id,s]of Object.entries(proof))check("proof_binding:"+id,S.body.includes(s));
 const head=R.declaration(I.headten.raw,"same_head_ten_lower_reflected_one"),small=R.declaration(I.smallness.raw,"same_two_nongrowing_small_ports");
 check("headten_public13",head.groups.length===13&&/^theorem same_head_ten_lower_reflected_one/m.test(I.headten.raw));
 check("headten_exact_reflection",head.result.replace(/\s+/g,"")==="carryU(L-(i+1))=1");
 check("smallness_public8",small.groups.length===8);
 check("smallness_exact_residue",small.result.replace(/\s+/g,"").includes("carryBk=1→Bk%5=0∨Bk%5=1∨Bk%5=4"));
 check("same_headten_call_once",(S.body.match(/same_head_ten_lower_reflected_one/g)||[]).length===1);
 check("same_smallness_call_once",(S.body.match(/same_two_nongrowing_small_ports/g)||[]).length===1);
 check("two_actual_matched_phase_calls",(S.body.match(/same_matched_ancestor_phase_step/g)||[]).length===2);
 const pa=JSON.parse(I.parent_admission.raw),ha=JSON.parse(I.headten_admission.raw),sa=JSON.parse(I.smallness_admission.raw);
 check("parent_admitted",pa.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");check("headten_admitted",ha.status==="THREE_PASS_COMPONENT");check("headten_historical_pool_false",ha.canonical_pool_admission===false);check("smallness_admitted",sa.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 check("smallness_current_source",samePin(sa.source,I.smallness.pin));
 for(const[name,obj]of [["source",I.source],["audit",I.audit],["parent_source",I.parent],["parent_audit",I.parent_audit]])check("author_type_binding:"+name,samePin(I.author_types.doc[name],obj.pin));
 check("author_parser_origin",samePin(I.author_types.doc.type_parser,I.author_parser.pin));
 check("retained_author_scalar156",I.author_scalar.doc.checks===156&&I.author_scalar.doc.applicable===5);
 check("reader_identity",H.fingerprint(D.reader.text).git_blob_sha1==="4e2bf96be8d4f8c3e11bfc23b455e269a67594fb");
 return{schema:"p196-source280-independent-current-comparisons-v1",source:I.source.pin,full_literal_audit:I.audit.pin,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,comparisons:rows,definition_map_entries:11,reached:[...used].sort(),old_suite_executions:0,author_scalar_reexecutions:0,native_executions:0,provider_executions:0};
}
