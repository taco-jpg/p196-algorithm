function review284(I,R){
 const rows=[];const add=(id,pass,detail=null)=>rows.push({id,pass:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), norm=R.normalizer({});
 const eq=(a,b)=>same(norm(a),norm(b)), s=R.strip(I.source.text),a=R.strip(I.audit.text);
 const S=R.declaration(I.source.text,"same_selected_five_fifteen_endpoint_exclusions");
 const A=R.declaration(I.audit.text,"literal_same_selected_five_fifteen_endpoint_exclusions");
 const P=R.declaration(I.parent_source.text,"same_selected_five_fifteen_small_return");
 const PA=R.declaration(I.parent_audit.text,"literal_same_selected_five_fifteen_small_return");
 const D=R.defFrom(I.source.text,"FiveFifteenEndpointExclusions");
 const defs={...I.prior_type_evidence.json.definitions,
   FiveFifteenSmallReturn:R.defFrom(I.parent_source.text,"FiveFifteenSmallReturn"),
   FiveFifteenEndpointExclusions:D};
 const expand=R.normalizer(defs);
 const expectedNames=["P","U","W","L","finish","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","atExit"];
 add("original22_names",same(S.groups.map(x=>x.name),expectedNames)&&same(A.groups.map(x=>x.name),expectedNames));
 for(let i=0;i<22;i++){
   add("unchanged_source_input."+expectedNames[i],S.groups[i].name===P.groups[i].name&&eq(S.groups[i].ast,P.groups[i].ast));
   add("unchanged_accepted_literal_input."+expectedNames[i],A.groups[i].name===PA.groups[i].name&&eq(A.groups[i].ast,PA.groups[i].ast));
   add("full_current_input_expansion."+expectedNames[i],same(expand(S.groups[i].ast),norm(A.groups[i].ast)));
 }
 add("whole279_source_retained",S.resultAst[0]==="op"&&S.resultAst[1]==="∧"&&eq(S.resultAst[2],P.resultAst));
 add("whole279_accepted_literal_retained",A.resultAst[0]==="op"&&A.resultAst[1]==="∧"&&eq(A.resultAst[2],PA.resultAst));
 add("entire_current_result_fully_expanded",same(expand(S.resultAst),norm(A.resultAst)));
 add("new_guard_fully_expanded",same(expand(S.resultAst[3]),norm(A.resultAst[3])));
 let np=S.resultAst[3],pp=P.resultAst[3],guards=0;while(np[0]==="op"&&np[1]==="→"&&pp[0]==="op"&&pp[1]==="→"){if(!eq(np[2],pp[2]))break;guards++;np=np[3];pp=pp[3];}
 add("same_seven_parent_guards",guards===7&&np[0]==="app"&&pp[0]==="app");
 const expected=R.parse("let Q := nextColumns (nextColumns (nextColumns U L) L) L\nlet n := (((((finish+1)+1)+1)+1)+1)\nlet l := ((n+1)+1)+1\n(U l=0 → Q l≠12) ∧ (U l=3 → Q l≠9 ∧ Q l≠16)");
 add("exact_three_same_index_exclusions",eq(D.ast,expected)&&same(D.params,["_P","U","_W","L","finish"]));
 const imports=x=>[...R.strip(x).matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1].trim());
 add("exact_two_source_imports",same(imports(I.source.text),["OneEightLow111FiveFifteenSmallReturnCore","HeadTenTransientReflectedCarries"]));
 add("exact_audit_import",same(imports(I.audit.text),["OneEightLow111FiveFifteenEndpointExclusionsCore"]));
 const queries=x=>[...R.strip(x).matchAll(/^#(check|print axioms)\s+([^\n]+)/gm)].map(m=>[m[1],m[2].trim()]);
 add("source_complete_two_queries",same(queries(I.source.text),[["check",S.name],["print axioms",S.name]]));
 add("audit_complete_two_queries",same(queries(I.audit.text),[["check",A.name],["print axioms",A.name]]));
 const declarations=[...s.matchAll(/^(?:(private) )?(theorem|def)\s+(\w+)/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3]}));
 add("one_public_theorem_one_predicate",declarations.filter(x=>!x.private&&x.kind==="theorem").length===1&&declarations.filter(x=>x.kind==="def").length===1);
 add("fifteen_private_theorems",declarations.filter(x=>x.private).length===15);
 const opts=x=>[...R.strip(x).matchAll(/^set_option\s+([^\n]+)/gm)].map(m=>m[1].trim());
 add("unchanged_options",same(opts(I.source.text),opts(I.parent_source.text))&&same(opts(I.audit.text),opts(I.parent_audit.text)));
 add("no_proof_bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s+"\n"+a));
 const copied=["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended"];
 for(const n of copied){const c=R.declaration(I.source.text,n),p=R.declaration(I.parent_source.text,n);add("copied_helper_exact."+n,c.header===p.header&&c.body===p.body);}
 add("same_finish_parent_call",S.body.includes("same_selected_five_fifteen_small_return P U W L finish\n    hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 add("whole_parent_conjunction_proof",S.body.includes("refine ⟨parent,?_⟩"));
 add("selected_return_projection",S.body.includes("have ret := parent.2 pOne qEleven uNine qFifteenBefore uFive qFive qFifteen"));
 add("room_from_parent_not_new_binder",S.body.includes("obtain ⟨room,_jFrame,kFrame,lFrame,oldRows,_highs,lows,qSeventeen,qEighteen⟩ := ret")&&S.body.includes("change m<W at room"));
 add("same_four_local_indices",["let j := n+1","let k := j+1","let l := k+1","let m := l+1"].every(x=>S.body.includes(x)));
 add("actual_named_parent_rows",["change T l=2*U l+1+a at tLRow","change R l=2*T l+b at rLRow","change Q l=(R l+1)%10+(R l+c)%10 at qLRow"].every(x=>S.body.includes(x)));
 add("actual_B_C_admissibility_qualified",S.body.includes("NormalizationBridge.admissible_next Q L hQ")&&S.body.includes("NormalizationBridge.admissible_next B N hB")&&!/(?<!\.)\badmissible_next\b/.test(S.body));
 add("low_Q_ordered_rewrite",S.body.includes("have low := row_low Q l\n    rw [qLowL] at low\n    change carry Q m=(Q l+1)/10 at low"));
 add("no_removed_qHighK_assertion",!/\bqHighK\b/.test(s));
 add("actual_global_smallness_at_m",S.body.includes("have small := hsmall m mN")&&S.body.includes("rw [row_ng C N m hC mN hcC] at small"));
 add("actual_matching_phase_call",S.body.includes("(same_matched_ancestor_phase_step P U W l (U l)\n    hP room hGrowP hPU (by omega) matchedL).2"));
 add("actual_lower_headten_call",S.body.includes("same_head_ten_lower_reflected_one P U W L m\n        hP hU hLW hGrowP hPU hP0 room lower"));
 const HD=R.declaration(I.headten_source.text,"same_head_ten_lower_reflected_one");
 add("HeadTen_actual13_header",HD.groups.length===13&&same(HD.groups.map(g=>g.name),["P","U","W","L","i","hP","hU","hLW","hGrowP","hPU","hP0","hi","lower"]));
 add("HeadTen_actual_reflected_index",eq(HD.resultAst,R.parse("carry U (L-(i+1))=1")));
 const PH=R.declaration(I.phase.text,"same_matched_ancestor_phase_step");
 add("actual_phase11_header",PH.groups.length===11&&same(PH.groups.map(g=>g.name),["A","P","V","i","base","hA","hi","hGrowA","hAP","hBase","hMatch"]));
 add("phase_room_index",eq(PH.groups.find(g=>g.name==="hi").ast,R.parse("i+1<V")));
 add("source_namespaces",s.includes("open P196.Research.ActualAncestorPhaseClosure")&&s.includes("open P196.Research.HeadTenTransientReflectedCarries"));
 add("Foundation_normalization_namespace",I.foundation.text.includes("namespace NormalizationBridge")&&I.foundation.text.includes("theorem admissible_next"));
 add("parent_admission_exact_source_audit",I.parent_admission.json.source.git_blob_sha1===I.parent_source.pin.git_blob_sha1&&I.parent_admission.json.full_literal_audit.git_blob_sha1===I.parent_audit.pin.git_blob_sha1&&I.parent_admission.json.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 add("HeadTen_admission_exact_source",I.headten_admission.json.source_binding.git_blob_sha1===I.headten_source.pin.git_blob_sha1&&I.headten_admission.json.status==="THREE_PASS_COMPONENT");
 add("three_native_parent_stages_retained",same(I.parent_admission.json.native.three_stages.map(x=>x.kind),["compile","default_replay","full_literal_audit"]));
 const scalarNames=["zero_twelve_reflected","three_sixteen_reflected","three_nine_reflected","high111_low00_nine","high000_base_three_false","zero_twelve_future_false","three_sixteen_future_false"];
 for(const n of scalarNames){const z=R.declaration(I.source.text,n);add("scalar_context_only."+n,z.groups.every(g=>!/\b(Admissible|Matched|carry|nextColumns)\b/.test(g.type))&&!/\b(carry|nextColumns)\b/.test(z.result));}
 const nonUnderscore=declarations.filter(x=>x.private).map(x=>R.declaration(I.source.text,x.name)).flatMap(d=>d.groups.filter(g=>!g.name.startsWith("_")).map(g=>({declaration:d.name,binder:g.name,explicit_body_token:new RegExp("\\b"+g.name+"\\b").test(d.body),tactic_context_used:/\bomega\b|\bsimp_all\b/.test(d.body),reflexive_result_use:d.body==="rfl"&&new RegExp("\\b"+g.name+"\\b").test(d.result)})));
 add("private_binder_static_screen",nonUnderscore.every(x=>x.explicit_body_token||x.tactic_context_used||x.reflexive_result_use),{qualification:"Static token/context screen, not Lean linter execution.",bindings:nonUnderscore.length});
 add("unused_new_predicate_inputs_marked",D.params[0]==="_P"&&D.params[2]==="_W");
 add("literal_proof_same22_application",A.body.includes("P196.Research.OneEightLow111FiveFifteenEndpointExclusions.same_selected_five_fifteen_endpoint_exclusions\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 add("author_preflight_preserved",I.pre_native_author_corrections.json.native_invocations===0&&I.pre_native_author_corrections.json.changes.length===3);
 return{rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),source_public:S.name,audit_public:A.name,original_inputs:expectedNames,definition_names:Object.keys(defs),private_binder_screen:nonUnderscore,scope:"Current incremental source/type/API review; no author or old suite replay, no Lean execution."};
}