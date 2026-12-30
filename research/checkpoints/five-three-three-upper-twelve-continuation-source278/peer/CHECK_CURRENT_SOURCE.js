function reviewSource278(I,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const samePin=(a,b)=>a&&b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 for(const[k,v]of Object.entries(I))if(v.raw&&v.pin)check("current_whole_binding:"+k,samePin(H.fingerprint(v.raw),v.pin));
 const D=I.types.doc,R=new Function(D.reader.text+";return makeTypeReader;")()(),norm=R.normalizer(D.definitions),plain=R.normalizer({});
 const sn="same_selected_five_three_three_upper_twelve_continuation",ln="literal_"+sn,pn="same_selected_base_one_five_nonzero_next_ports";
 const S=R.declaration(I.source.raw,sn),A=R.declaration(I.audit.raw,ln),P=R.declaration(I.parent.raw,pn);
 const names=["P","U","W","L","finish","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","atExit"];
 check("source_original22",eq(S.groups.map(g=>g.name),names));
 check("audit_original22",eq(A.groups.map(g=>g.name),names));
 for(let i=0;i<22;i++){
  check("source_parent_input:"+names[i],eq(plain(S.groups[i].ast),plain(P.groups[i].ast)));
  check("full_literal_input:"+names[i],eq(norm(S.groups[i].ast),plain(A.groups[i].ast)));
 }
 check("whole_current273_parent",S.resultAst[0]==="op"&&S.resultAst[1]==="∧"&&eq(norm(S.resultAst[2]),norm(P.resultAst)));
 check("full_literal_result",eq(norm(S.resultAst),plain(A.resultAst)));
 const guard="P (finish+1)=1 → nextColumns (nextColumns (nextColumns U L) L) L (finish+1)=11 → U ((finish+1)+1)=9 → nextColumns (nextColumns (nextColumns U L) L) L ((((finish+1)+1)+1)+1)=15 → U (((((finish+1)+1)+1)+1)+1)=5 → nextColumns (nextColumns (nextColumns U L) L) L (((((finish+1)+1)+1)+1)+1)=3 → nextColumns (nextColumns (nextColumns U L) L) L ((((((finish+1)+1)+1)+1)+1)+1)=3 → FiveThreeThreeUpperTwelveContinuation P U W L finish";
 check("exact_same_witness_guard",eq(norm(S.resultAst[3]),norm(R.parse(guard))));
 check("author_guard_exact",eq(norm(R.parse(I.author_types.doc.guard)),norm(R.parse(guard))));
 check("exact_parent_application",S.body.includes("same_selected_base_one_five_nonzero_next_ports\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 check("literal_exact_application",A.body.replace(/\s+/g," ").trim()==="by exact P196.Research.OneEightLow111FiveThreeThreeUpperTwelveContinuation."+sn+" "+names.join(" "));
 const old=I.prior_types.doc.definitions;
 for(const n of Object.keys(old).filter(n=>n!=="FiveThreeTwelveForcedFifteen"))check("retained_definition:"+n,eq(D.definitions[n],old[n]));
 const current=R.defFrom(I.source.raw,"FiveThreeThreeUpperTwelveContinuation");
 check("current_definition_parameters",eq(current.params,D.definitions.FiveThreeThreeUpperTwelveContinuation.params));
 check("current_definition_body",eq(current.ast,D.definitions.FiveThreeThreeUpperTwelveContinuation.ast));
 const used=new Set();function visit(a){if(!Array.isArray(a))return;if(a[0]==="id"&&D.definitions[a[1]]&&!used.has(a[1])){used.add(a[1]);visit(D.definitions[a[1]].ast);}for(const v of a)if(Array.isArray(v))visit(v);}
 S.groups.forEach(g=>visit(g.ast));visit(S.resultAst);
 check("full11_reached_definitions",Object.keys(D.definitions).length===11&&used.size===11);
 const clean=R.strip(I.source.raw),ac=R.strip(I.audit.raw);
 check("exact_direct_imports",eq([...clean.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111BaseOneFiveNonzeroNextPortsCore","HeadTenTransientReflectedCarries"]));
 check("audit_direct_import",eq([...ac.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111FiveThreeThreeUpperTwelveContinuationCore"]));
 check("source_single_endpoint",eq([...clean.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[sn]));
 check("audit_single_endpoint",eq([...ac.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[ln]));
 check("private_helpers34",[...clean.matchAll(/^private theorem (\w+)/gm)].length===34);
 check("public_omega0",!/\bomega\b/.test(S.body));
 for(const[n,c]of [["source",clean],["audit",ac]]){
  check(n+":no_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(c));
  check(n+":exact_options",eq([...c.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"]));
 }
 check("source_queries2",eq([...clean.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>[m[1],m[2]]),[["check",sn],["print axioms",sn]]));
 check("audit_queries2",eq([...ac.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>[m[1],m[2]]),[["check",ln],["print axioms",ln]]));
 function decl(raw,name){const m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(raw);if(!m)throw Error(name);const rest=raw.slice(m.index),n=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);return rest.slice(0,n?n.index:rest.length).trim();}
 for(const n of ["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended"])check("zero_credit_copy:"+n,decl(I.source.raw,n)===decl(I.parent.raw,n));
 const bindings={
 same_n:"let n := (((((finish+1)+1)+1)+1)+1)",same_j:"let j := n+1",same_k:"let k := j+1",same_m:"let m := k+1",
 actual_parent_state:"parent.2 pOne qEleven uNine qFifteen uFive nonzero",
 selected_guard:"change Q n=3 at qThree",next_guard:"change Q j=3 at qThreeNext",
 actual_ports:"three_three_selected_ports (U j) (T j) (R j) oldA oldB oldC",
 selected_matched2:"have matchedTwo : Matched P W j 2",
 low_U_k:"change carry U k=U j/10 at uNext",
 low_T_k:"change carry T k=(T j+1)/10 at tNext",
 low_R_k:"change carry R k=R j/10 at rNext",
 actual_B_j:"change B j=Q j%10+Q n+(Q j+oldD)/10 at bJRow",
 actual_C_j:"change C j=(B j+1)%10+(B j+oldE)%10 at cJRow",
 actual_C_k_carry:"row.trans (current_C_carry (C j) (carry C j) cJRange cJBit)",
 B_admissibility:"NormalizationBridge.admissible_next Q L hQ",
 C_admissibility:"NormalizationBridge.admissible_next B N hB",
 high_U_k:"(row_high U L k hU kL).symm.trans oldAOne",
 high_T_k:"(row_high T L k hT kL).symm.trans oldBZero",
 high_R_k:"(row_high R L k hR kL).symm.trans oldCOne",
 matched_phase:"same_matched_ancestor_phase_step P U W j 2\n    hP kRoom hGrowP hPU (by decide) matchedTwo",
 actual_Q_grow:"row_grow Q L j hQ kL hcQ",
 ordered_rewrite:"rw [qLowK,Nat.add_zero,Nat.mod_eq_of_lt qDigit,qHigh,qThreeNext] at row",
 accepted_smallness:"same_two_nongrowing_small_ports B N k hB kN hcB hcC\n    (hsmall k kN)",
 excludes_q0:"bPorts.1.1 (zero_after_three_B (Q k) d (B k) zero dBit bRow)",
 u12_support:"low011_high101_short_support (U k) (T k) (R k) (Q k)",
 upper_phase_selection:"have upperK : UpperMismatch P W k",
 headten13_actual:"same_head_ten_upper_reflected_zero\n      P U W L k hP hU hLW hGrowP hPU hP0 kRoom upperK",
 reflected_R_value:"one_plus_subtract (Q k) c qEquation",
 actual_C_k:"change C k=(B k+carry B k)%10+(B k+e)%10 at row",
 actual_D_k:"change (C k+carry C k)%10+(C k+f)%10≤9 at small",
 C_k_support:"one_two_C (Q k) (C k) e f qCases eBit fBit cRow dSmall",
 C_m_carry:"row.trans cSupport.2.2.2.2",
 internal_m_room:"room_after_nonhead P W k hP kRoom hP0",
 high_U_m:"(row_high U L m hU mL).symm.trans aZero",
 high_T_m:"(row_high T L m hT mL).symm.trans bOne",
 high_R_m:"(row_high R L m hR mL).symm.trans cValue",
 actual_upper_step:"same_upper_ancestor_phase_step P U W k\n    hP mRoom hGrowP hPU upperK",
 next_range:"upper_next_at_least_four (U m) (T m) aa bb aaBit bbBit tHighM tRowM",
 next_matched_minimum:"upper_return_base_bound (U m) b' mLower emitted",
 further_room:"have furtherRoom : m+1<W",
 no_terminal_matched:"matched_five_nine_nonhead (P m) b' (carry P (W-m))",
 actual_B_m:"row_grow Q L k hQ mL hcQ",
 exact_Q_range:"upper_next_correlated_range (Q k) (U m) (T m) (R m)",
 upper9_selection:"nine_not_normal_upper b' bound impossible",
 upper9_rows:"upper_nine_rows (Q k) (T m) (R m) (Q m) aa bb cc",
 final_same_outputs:"exact ⟨upperM,tNine,rNine,aaZero,bbOne,oneCase,twoCase,uAfter,tAfter,rAfter⟩"
 };
 for(const[id,fragment]of Object.entries(bindings))check("proof_binding:"+id,S.body.includes(fragment));
 const HS=R.declaration(I.headten.raw,"same_head_ten_upper_reflected_zero"),BS=R.declaration(I.smallness.raw,"same_two_nongrowing_small_ports");
 check("headten_actual_public13",HS.groups.length===13&&/^theorem same_head_ten_upper_reflected_zero/m.test(I.headten.raw));
 check("smallness_actual_public8",BS.groups.length===8&&/^theorem same_two_nongrowing_small_ports/m.test(I.smallness.raw));
 check("headten_reflected_index",HS.result.replace(/\s+/g,"")==="carryU(L-(i+1))=0");
 check("smallness_excludes_actual_B3",BS.result.includes("B k≠3"));
 check("headten_call_once",(S.body.match(/same_head_ten_upper_reflected_zero/g)||[]).length===1);
 check("smallness_call_once",(S.body.match(/same_two_nongrowing_small_ports/g)||[]).length===1);
 check("phase_matched_call_once",(S.body.match(/same_matched_ancestor_phase_step/g)||[]).length===1);
 check("phase_upper_call_once",(S.body.match(/same_upper_ancestor_phase_step/g)||[]).length===1);
 const pa=JSON.parse(I.parent_admission.raw),ha=JSON.parse(I.headten_admission.raw),sa=JSON.parse(I.smallness_admission.raw);
 check("parent_actual_source",I.parent.pin.git_blob_sha1==="5cb593dc596c6fb17b4112c49986dc05e0e95965");
 check("parent_actual_audit",I.parent_audit.pin.git_blob_sha1==="ae5dff4b3288415c2406faa84c5cca69c0e49caf");
 check("parent_actual_admission",pa.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 check("headten_three_pass",ha.status==="THREE_PASS_COMPONENT");
 check("headten_pool_flag_historical",ha.canonical_pool_admission===false);
 check("smallness_actual_admission",sa.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 check("smallness_current_source",sa.source.git_blob_sha1===I.smallness.pin.git_blob_sha1);
 const ad=I.author_descriptor.doc;
 for(const[name,obj]of [["source",I.source],["full_literal_audit",I.audit],["author_main",I.author_main],["current_own_carrier",I.author_carrier],["bounded_origin_index",I.author_index],["whole_readback",I.author_readback]])check("descriptor_join:"+name,samePin(ad[name],obj.pin));
 for(const[path,f]of Object.entries(I.author_carrier.doc.files))check("current_author_body:"+path,samePin(H.fingerprint(f.text),f.pin));
 check("author_candidate_uncompiled",ad.status==="SOURCE_ONLY_UNCOMPILED");
 check("author_no_independent_authority",ad.current_independent_review===null);
 check("no_public_native_claim",ad.actual_native_claim===false);
 check("type_reader_identity",H.fingerprint(D.reader.text).git_blob_sha1==="4e2bf96be8d4f8c3e11bfc23b455e269a67594fb");
 return{schema:"p196-source278-independent-current-comparisons-v1",source:I.source.pin,full_literal_audit:I.audit.pin,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,comparisons:rows,reached_definitions:[...used].sort(),prior_author_suite_runs:0,prior_review_suite_runs:0,native_executions:0,provider_executions:0};
}
