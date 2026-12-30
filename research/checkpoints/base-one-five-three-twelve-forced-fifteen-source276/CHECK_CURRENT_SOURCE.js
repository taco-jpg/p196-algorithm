function review276(I,H){
 const rows=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(id,ok,detail){rows.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
 const pinEq=(a,b)=>a&&b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 for(const[k,v]of Object.entries(I))check("whole_input:"+k,pinEq(H.fingerprint(v.raw),v.pin),v.pin.git_blob_sha1);
 const D=I.types.doc,R=new Function(D.reader.text+";return makeTypeReader;")()();
 check("reader_exact_retained_identity",H.fingerprint(D.reader.text).git_blob_sha1==="4e2bf96be8d4f8c3e11bfc23b455e269a67594fb");
 const defs={},origins={};
 function def(n,raw,pin){defs[n]=R.defFrom(raw,n);origins[n]=pin;}
 const prior=I.prior_types.doc.definitions;
 defs.Matched={params:prior.Matched.params,ast:R.parse(prior.Matched.expression)};
 origins.Matched=prior.Matched.origin;
 def("Admissible",I.foundation_binding.doc.defining_inputs.exact_admissible_definition.body,I.foundation_binding.doc.defining_inputs.exact_admissible_definition.origin);
 for(const n of ["LowerMismatch","UpperMismatch"])def(n,I.phase.raw,I.phase.pin);
 def("LowerFourMatchedExit",I.source242.raw,I.source242.pin);
 def("BaseOneElevenNineContinuation",I.source260.raw,I.source260.pin);
 def("BaseOneMatchedOneNextPorts",I.source261.raw,I.source261.pin);
 def("BaseOneFifteenNextPorts",I.source264.raw,I.source264.pin);
 for(const n of ["FiveNonzeroScalarPorts","BaseOneFiveNonzeroNextPorts"])def(n,I.parent.raw,I.parent.pin);
 def("FiveThreeTwelveForcedFifteen",I.source.raw,I.source.pin);
 for(const[n,d]of Object.entries(defs)){
   check("definition_parameters:"+n,eq(d.params,D.definitions[n]?.params));
   check("definition_ast:"+n,eq(d.ast,D.definitions[n]?.ast));
 }
 const norm=R.normalizer(defs),plain=R.normalizer({});
 const sn="same_selected_five_three_twelve_forces_fifteen",ln="literal_"+sn,pn="same_selected_base_one_five_nonzero_next_ports";
 const S=R.declaration(I.source.raw,sn),A=R.declaration(I.audit.raw,ln),P=R.declaration(I.parent.raw,pn);
 const names=["P","U","W","L","finish","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","atExit"];
 check("source_original22_names",eq(S.groups.map(g=>g.name),names));
 check("literal_original22_names",eq(A.groups.map(g=>g.name),names));
 check("parent_original22_names",eq(P.groups.map(g=>g.name),names));
 for(let i=0;i<22;i++){
   check("same_parent_input:"+names[i],eq(plain(S.groups[i].ast),plain(P.groups[i].ast)));
   check("full_literal_input:"+names[i],eq(norm(S.groups[i].ast),plain(A.groups[i].ast)));
 }
 check("complete_literal_result",eq(norm(S.resultAst),plain(A.resultAst)));
 check("entire_parent_first_conjunct",S.resultAst[0]==="op"&&S.resultAst[1]==="∧"&&eq(norm(S.resultAst[2]),norm(P.resultAst)));
 const expectedGuard=R.parse("P (finish+1)=1 → nextColumns (nextColumns (nextColumns U L) L) L (finish+1)=11 → U ((finish+1)+1)=9 → nextColumns (nextColumns (nextColumns U L) L) L ((((finish+1)+1)+1)+1)=15 → U (((((finish+1)+1)+1)+1)+1)=5 → nextColumns (nextColumns (nextColumns U L) L) L (((((finish+1)+1)+1)+1)+1)=3 → nextColumns (nextColumns (nextColumns U L) L) L ((((((finish+1)+1)+1)+1)+1)+1)=12 → FiveThreeTwelveForcedFifteen P U W L finish");
 check("exact_seven_conclusion_guards",eq(norm(S.resultAst[3]),norm(expectedGuard)));
 let reached=new Set();
 function visit(a){if(!Array.isArray(a))return;if(a[0]==="id"&&defs[a[1]]&&!reached.has(a[1])){reached.add(a[1]);visit(defs[a[1]].ast);}for(const v of a)if(Array.isArray(v))visit(v);}
 S.groups.forEach(g=>visit(g.ast));visit(S.resultAst);
 check("definition_map_size_11",Object.keys(defs).length===11);
 check("actually_reached_10",reached.size===10,[...reached].sort());
 check("only_unreached_UpperMismatch",eq(Object.keys(defs).filter(x=>!reached.has(x)),["UpperMismatch"]));
 const sourceClean=R.strip(I.source.raw),auditClean=R.strip(I.audit.raw);
 check("source_only_two_direct_imports",eq([...sourceClean.matchAll(/^import\s+([^\n]+)/gm)].map(m=>m[1]),["OneEightLow111BaseOneFiveNonzeroNextPortsCore","HeadTenTransientReflectedCarries"]));
 check("audit_import",/^import OneEightLow111FiveThreeTwelveForcedFifteenCore$/m.test(auditClean));
 check("source_single_public_theorem",eq([...sourceClean.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[sn]));
 check("audit_single_literal_theorem",eq([...auditClean.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),[ln]));
 check("source_queries_2",eq([...sourceClean.matchAll(/^#(check|print axioms)\s+(.+)$/gm)].map(m=>[m[1],m[2]]),[["check",sn],["print axioms",sn]]));
 check("audit_queries_2",eq([...auditClean.matchAll(/^#(check|print axioms)\s+(.+)$/gm)].map(m=>[m[1],m[2]]),[["check",ln],["print axioms",ln]]));
 check("literal_direct_exact_call",A.body.replace(/\s+/g," ").trim()==="by exact P196.Research.OneEightLow111FiveThreeTwelveForcedFifteen."+sn+" "+names.join(" "));
 for(const [n,c]of [["source",sourceClean],["audit",auditClean]]){
   check(n+":no_unproved_or_native_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(c));
   check(n+":unchanged_explicit_options",eq([...c.matchAll(/^set_option\s+(.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"]));
 }
 check("public_proof_no_omega",!/\bomega\b/.test(S.body));
 check("parent_call_exact22",S.body.includes("same_selected_base_one_five_nonzero_next_ports\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 check("whole_parent_returned",S.body.includes("refine ⟨parent,?_⟩"));
 const copies=["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended"];
 function rawDecl(raw,name){const m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(raw);if(!m)throw Error(name);const rest=raw.slice(m.index),n=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);return rest.slice(0,n?n.index:rest.length).trim();}
 for(const n of copies)check("zero_credit_exact_copy:"+n,rawDecl(I.source.raw,n)===rawDecl(I.parent.raw,n));
 const newNames=[...sourceClean.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]).filter(x=>!copies.includes(x));
 check("new_nat_only_helpers_16",newNames.length===16);
 for(const n of newNames){const d=R.declaration(I.source.raw,n);check("nat_prop_helper:"+n,!/\b(Admissible|carry|nextColumns|Matched|LowerMismatch|UpperMismatch)\b/.test(d.header));}
 const head=R.declaration(I.headten.raw,"same_head_ten_upper_reflected_zero");
 check("headten_public13",head.groups.length===13&&!/^private /m.test(head.header));
 check("headten_result_actual_index",eq(plain(head.resultAst),plain(R.parse("carry U (L-(i+1))=0"))));
 check("headten_call_all13",S.body.includes("same_head_ten_upper_reflected_zero P U W L l\n        hP hU hLW hGrowP hPU hP0 lRoom upper"));
 check("headten_called_once",(S.body.match(/same_head_ten_upper_reflected_zero/g)||[]).length===1);
 check("phase_calls_exact_indices",S.body.includes("same_matched_ancestor_phase_step P U W j 3\n    hP kRoom")&&S.body.includes("same_matched_ancestor_phase_step P U W k 6\n    hP lRoom"));
 const assertions={
   original_selected_state:"parent.2 pOne qEleven uNineBefore qFifteen uFive nonzero",
   same_n:"let n := (((((finish+1)+1)+1)+1)+1)",
   same_j:"let j := n+1",
   same_k:"let k := j+1",
   same_l:"let l := k+1",
   current_q_normalization:"change Q j=12 at qTwelve",
   reflected_k_input:"change a=(U k+ka)/10 at row",
   reflected_l_input:"change ka=(U l+la)/10 at row",
   actual_r_high:"have lRHigh : (R l+lc)/10=kc := (row_high R L l hR lL).symm",
   admissible_B:"NormalizationBridge.admissible_next Q L hQ",
   admissible_C:"NormalizationBridge.admissible_next B N hB",
   actual_C_incoming:"have row := row_low C j",
   actual_D_small:"have small := hsmall k kN",
   actual_D_small_index:"change (C k+carry C k)%10+(C k+kf)%10≤9 at small",
   small_reflected_B:"four_small_c_nine ke kf (C k)",
   actual_l_growing_row:"have row := row_grow Q L k hQ lL hcQ",
   ordered_mod_rewrite:"rw [lQLow,Nat.add_zero,kQOne,\n      Nat.mod_eq_of_lt (one_bit_lt_ten kd kdBit),lQHigh] at row",
   same_upper_index:"have upperPort : U l=16 → la=0 := by",
   derived_l_room:"room_after_nonhead P W k hP kRoom hP0 kNotHead",
   derived_further_room:"room_after_nonhead P W l hP lRoom hP0 lNotHead"
 };
 for(const[k,v]of Object.entries(assertions))check("current_proof_binding:"+k,S.body.includes(v));
 const pa=I.parent_admission.doc,ha=I.headten_admission.doc;
 check("actual_parent_admitted",pa.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 check("actual_parent_source",pinEq(pa.source,I.parent.pin));
 check("actual_parent_full_audit",pinEq(pa.full_literal_audit,I.parent_audit.pin));
 check("actual_parent_source_peer",pinEq(pa.genuine_source_peer,I.parent_peer.pin));
 check("parent_actual_native_identity",pa.native.head==="7d1e45fdd2e1684dad7ecb0d13bf52c08341e4cc"&&pa.native.run_id===52741895862&&pa.native.job_id===163236917330);
 check("parent_addon_no_provider_execution",I.parent_addon.doc.provider_compile===0&&I.parent_addon.doc.provider_replay===0);
 check("parent_addon_object_identity",pinEq(I.parent_addon.doc.identity,pa.object));
 check("headten_actual_admission",ha.status==="THREE_PASS_COMPONENT"&&pinEq(ha.source_binding,I.headten.pin));
 check("candidate_still_source_only",I.author_main.doc.status==="SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW"&&I.author_main.doc.fresh_native_authority===null);
 check("candidate_pin_join_source",pinEq(I.author_main.doc.source,I.source.pin));
 check("candidate_pin_join_audit",pinEq(I.author_main.doc.audit,I.audit.pin));
 check("current_index_source_audit",["source","audit"].every(k=>I.author_index.doc.entries.some(e=>pinEq(e.pin,I[k].pin))));
 check("author_prior_parent_pending_is_historical",I.author_main.doc.parent.native_observation.includes("pending")&&pa.status.startsWith("ADMITTED"));
 return {schema:"p196-source276-independent-current-comparisons-v1",source:I.source.pin,audit:I.audit.pin,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,comparisons:rows,definition_origins:origins,reached_definitions:[...reached].sort(),historical_suites_executed:0,native_executions:0};
}