function checkSource279(I,H){
 const rows=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,pass,detail)=>rows.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const pinEq=(a,b)=>a&&b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 for(const[k,v]of Object.entries(I))if(v.raw&&v.pin)check("whole_binding:"+k,pinEq(H.fingerprint(v.raw),v.pin));
 const D=I.types.doc,R=new Function(D.reader.text+";return makeTypeReader;")()(),norm=R.normalizer(D.definitions),plain=R.normalizer({});
 const sn="same_selected_five_fifteen_small_return",ln="literal_"+sn,pn="same_selected_base_one_five_nonzero_next_ports";
 const S=R.declaration(I.source.raw,sn),A=R.declaration(I.audit.raw,ln),P=R.declaration(I.parent.raw,pn);
 const names=["P","U","W","L","finish","hP","hU","hT","hR","hQ","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","hcQ","hcB","hcC","hsmall","atExit"];
 check("source_original22",eq(S.groups.map(g=>g.name),names));check("literal_original22",eq(A.groups.map(g=>g.name),names));
 for(let i=0;i<22;i++){check("same_parent_input:"+names[i],eq(plain(S.groups[i].ast),plain(P.groups[i].ast)));check("full_literal_input:"+names[i],eq(norm(S.groups[i].ast),plain(A.groups[i].ast)));}
 check("whole_parent_conjunct",S.resultAst[0]==="op"&&S.resultAst[1]==="∧"&&eq(norm(S.resultAst[2]),norm(P.resultAst)));
 check("complete_literal_result",eq(norm(S.resultAst),plain(A.resultAst)));
 check("exact_branch_guards",eq(norm(S.resultAst[3]),norm(R.parse(I.guards))));
 check("exact22_parent_call",S.body.includes("same_selected_base_one_five_nonzero_next_ports\n    P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0\n    hcU hcT hcR hcQ hcB hcC hsmall atExit"));
 const old=I.prior_types.doc.definitions;
 for(const n of Object.keys(old).filter(n=>n!=="FiveThreeTwelveForcedFifteen"))check("unchanged_inherited_definition:"+n,eq(D.definitions[n],old[n]));
 const current=R.defFrom(I.source.raw,"FiveFifteenSmallReturn");
 check("current_definition_parameters",eq(current.params,D.definitions.FiveFifteenSmallReturn.params));
 check("current_definition_body",eq(current.ast,D.definitions.FiveFifteenSmallReturn.ast));
 let used=new Set();function visit(a){if(!Array.isArray(a))return;if(a[0]==="id"&&D.definitions[a[1]]&&!used.has(a[1])){used.add(a[1]);visit(D.definitions[a[1]].ast);}for(const v of a)if(Array.isArray(v))visit(v);}S.groups.forEach(g=>visit(g.ast));visit(S.resultAst);
 check("map11_reached10",Object.keys(D.definitions).length===11&&used.size===10);
 check("only_UpperMismatch_unused",eq(Object.keys(D.definitions).filter(k=>!used.has(k)),["UpperMismatch"]));
 const clean=R.strip(I.source.raw),ac=R.strip(I.audit.raw);
 check("sole_import_actual273",eq([...clean.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["OneEightLow111BaseOneFiveNonzeroNextPortsCore"]));
 check("no_HeadTen_import_or_call",!/\bHeadTenTransientReflectedCarries\b|same_head_ten_/.test(clean));
 check("source_one_endpoint",eq([...clean.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[sn]));
 check("audit_one_endpoint",eq([...ac.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[ln]));
 check("public_no_omega",!/\bomega\b/.test(S.body));
 for(const[n,c]of [["source",clean],["audit",ac]]){check(n+":no_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(c));check(n+":options",eq([...c.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false","maxRecDepth 2048","maxHeartbeats 8000000"]));}
 check("source_queries2",eq([...clean.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>[m[1],m[2]]),[["check",sn],["print axioms",sn]]));
 check("audit_queries2",eq([...ac.matchAll(/^#(check|print axioms) (.+)$/gm)].map(m=>[m[1],m[2]]),[["check",ln],["print axioms",ln]]));
 check("literal_exact_original22_application",A.body.replace(/\s+/g," ").trim()==="by exact P196.Research.OneEightLow111FiveFifteenSmallReturn."+sn+" "+names.join(" "));
 function decl(raw,name){const m=new RegExp("^(?:private )?(?:theorem|def)\\s+"+name+"\\b","m").exec(raw);if(!m)throw Error(name);const rest=raw.slice(m.index),n=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);return rest.slice(0,n?n.index:rest.length).trim();}
 const copies=["row_bit","row_high","row_low","row_ng","row_grow","room_after_nonhead","inside_extended"];
 for(const n of copies)check("exact_zero_credit273_copy:"+n,decl(I.source.raw,n)===decl(I.parent.raw,n));
 check("exact_zero_credit228_head_copy",decl(I.source.raw,"head_ten_next_three_low_zero")===decl(I.reference228.raw,"head_ten_next_three_low_zero"));
 const helpers=[...clean.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);check("private_helpers37",helpers.length===37);
 const bindings={
   selected_parent:"parent.2 pOne qEleven uNineBefore qFifteenBefore uFive nonzero",
   original_u_guard:"change U n=5 at uFive",
   current_q_guard:"change Q n=5 at qFive",
   next_q_guard:"change Q j=15 at qFifteen",
   same_n:"let n := (((((finish+1)+1)+1)+1)+1)",same_j:"let j := n+1",same_k:"let k := j+1",same_l:"let l := k+1",
   first_phase:"same_matched_ancestor_phase_step P U W j 9\n    hP kRoom",
   second_phase:"same_matched_ancestor_phase_step P U W k 0\n    hP lRoom",
   current_high_U:"change a=(U k+ka)/10 at row",
   current_high_T:"change b=(T k+kb)/10 at row",
   later_high_U:"change ka=(U l+la)/10 at row",
   later_high_T:"change kb=(T l+lb)/10 at row",
   same_R_high:"have lRHigh : (R l+lc)/10=kc := (row_high R L l hR lL).symm",
   actual_B_admissibility:"NormalizationBridge.admissible_next Q L hQ",
   actual_C_admissibility:"NormalizationBridge.admissible_next B N hB",
   actual_B_low:"exact row.trans (fourteen_fifteen_low (B k) bKCases)",
   actual_growing_row:"have row := row_grow Q L k hQ lL hcQ",
   actual_Q_high:"have lQHigh : kd=(Q l+ld)/10 := row_high Q L l hQ lL",
   actual_C_row:"change C l=(B l+carry B l)%10+(B l+le)%10 at row",
   actual_D_small:"have small := hsmall l lN",
   excludes_large_case:"large_return_not_small (Q l) (B l) (C l)",
   strict_value_drop:"small_return_drop (U l) (U n) uSmall uFive",
   internal_room:"room_after_nonhead P W k hP kRoom hP0 kNotHead",
   terminal_width:"terminal_width W l lRoom room",
   terminal_head:"rw [index,hP0] at reflected",
   terminal_zero_supplier:"head_ten_next_three_low_zero P U W L\n        hP hU hT hLW hGrowP hPU hP0 hcU hcT",
   terminal_high_index:"terminal_high_index W L l hLW terminal",
   terminal_D_contradiction:"terminal_return_not_small (Q k) (B l) (C l)",
   exact_final_correlation:"correlations.1,correlations.2"
 };
 for(const[k,v]of Object.entries(bindings))check("proof_binding:"+k,S.body.includes(v));
 check("parent_actual_source",pinEq(I.parent_admission.doc.source,I.parent.pin));
 check("parent_actual_audit",pinEq(I.parent_admission.doc.full_literal_audit,I.parent_audit.pin));
 check("parent_actual_status",I.parent_admission.doc.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT");
 check("reader_identity",H.fingerprint(D.reader.text).git_blob_sha1==="4e2bf96be8d4f8c3e11bfc23b455e269a67594fb");
 return{schema:"p196-source279-current-author-comparisons-v1",source:I.source.pin,audit:I.audit.pin,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,comparisons:rows,definition_map_entries:11,reached:[...used].sort(),historical_suites_rerun:0,native_executions:0};
}