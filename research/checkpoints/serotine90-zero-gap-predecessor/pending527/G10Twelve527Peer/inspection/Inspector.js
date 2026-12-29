function inspectG10TwelvePeer(I,H){
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,detail}),clean=s=>s.replace(/\s+/g,"");
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

 const S=I.selection,P=I.suppliers;
 const cases=def(P.ancestor.body,"TenElevenAncestorCases"),cases10=cases.replace(/\ba\b/g,"10");
 const subst={a:"(u 4)",q:"(q 4)",s:"(s 4)",x:"(carry q (K - 4))",y:"(carry q (K - 5))",z:"(carry s (J - 5))",low:"(carry q 5)"};
 const casesPhys=cases.replace(/\b(a|q|s|x|y|z|low)\b/g,k=>subst[k]);
 const call="TenElevenAncestorCases (u 4) (q 4) (s 4)\n    (carry q (K - 4)) (carry q (K - 5))\n    (carry s (J - 5)) (carry q 5)";
 const ancestor=def(P.ancestor.body,"TenElevenAncestorFifth").replace(call,"("+casesPhys+")");
 const history=def(P.history.body,"AncestorHistory").replace("OneSixFourContract q K","("+def(P.history.body,"OneSixFourContract")+")").replace("TenFourteenNineContract s J","("+def(P.history.body,"TenFourteenNineContract")+")");
 const fifth=def(P.fifth.body,"TenElevenFifthResult").replace(/\bg3\b/g,"10").replace(/\bg4\b/g,"12");
 const expand=h=>h.replaceAll("TenElevenAncestorCases 10 q s x y z low","("+cases10+")").replaceAll("AncestorHistory s q u J K L","("+history+")").replaceAll("TenElevenAncestorFifth s q u J K","("+ancestor+")").replaceAll("TenElevenFifthResult u L 10 12","("+fifth+")");
 ck("all_whole_input_identities",[...Object.values(S),...Object.values(P)].every(x=>{const z=H(x.body);return z.git_blob===x.identity.git_blob&&z.bytes===x.identity.bytes&&z.sha256===x.identity.sha256;}),"Exact full selected and supplier bodies.");
 const groups=[["Ancestor","AncestorAudit",0],["Raw","RawAudit",1],["Terminal","TerminalAudit",2]];
 for(const [sk,ak,mi] of groups){const ex=examples(S[ak].body),eps=I.expected_modules[mi].endpoints;ck(sk+"_complete_example_count",ex.length===eps.length,ex.length);for(let j=0;j<eps.length;j++){const e=eps[j],h=header(S[sk].body,e.name);ck(e.name+"_full_binder_count",arity(h)===e.full_inputs,{observed:arity(h),expected:e.full_inputs});ck(e.name+"_whole_expanded_type",clean(expand(h))===clean(ex[j]),{source:expand(h).length,audit:ex[j].length});}}
 const name=I.expected_modules[3].endpoints[0].name,actual=split(header(S.Actual.body,name)),parent=split(header(P.parent.body,"actual196000_terminal100_ten_six_excluded")),ae=examples(S.ActualAudit.body),pe=examples(P.parent_audit.body);
 ck("actual_single_full_audit",ae.length===1&&pe.length===1,{actual:ae.length,parent:pe.length});
 ck("actual_original23_parameters",arity(header(S.Actual.body,name))===23&&clean(actual.params)===clean(parent.params)&&clean(split(ae[0]).params)===clean(parent.params),"No new actual premise.");
 const appended="(columnSum g W 3 = 10 → columnSum g W 4 ≠ 12)";
 ck("actual_entire_named_parent_retained",clean(actual.result)===clean("("+parent.result.trim()+") ∧ "+appended),{parent_characters:parent.result.trim().length});
 ck("actual_entire_expanded_parent_retained",clean(split(ae[0]).result)===clean("("+split(pe[0]).result.trim()+") ∧ "+appended),{parent_characters:split(pe[0]).result.trim().length});
 ck("prior_audit_namespace_opens_retained",P.parent_audit.body.split("\n").filter(x=>x.startsWith("open ")).every(x=>S.ActualAudit.body.includes(x)),"Full imported predicate scope retained.");
 ck("all_ten_axiom_endpoints_bound",I.expected_modules.every((m,j)=>{const keys=[["Ancestor","AncestorAudit"],["Raw","RawAudit"],["Terminal","TerminalAudit"],["Actual","ActualAudit"]][j];return m.endpoints.every(e=>S[keys[0]].body.includes("#print axioms "+e.name)&&S[keys[1]].body.includes("#print axioms "+m.module+"."+e.name));}),"Exact complete source/audit endpoint names.");
 const win=S.Ancestor.body,raw=S.Raw.body,term=S.Terminal.body,act=S.Actual.body;
 ck("both_Q4_arms_and_equality17",win.includes("seven_window_core")&&win.includes("sixteen_upper_core")&&win.includes("v ≤ 17 ∧ (v = 17 → q = 7 ∧ low = 0 ∧ a = 9 ∧ y = 1)"),"Q4=7/16 retained; equality17 fixes SAME Q5=9.");
 ck("same_dual_nine_start5",win.includes("hQL6 : carry q 6 = 0")&&win.includes("hQB6 : carry q (K - 6) = 1")&&win.includes("q u K L 5 hq hu hLK h5K hQ.1 hMapQ hQ5 hQL6 hQB6"),"Original SAME q/u and supplied map; active5 derived fromK>=6.");
 ck("dual_nine_repaired_API_literal",["zero_low_nine_step_core","growing_zero_low_nine_tail_impossible","growing_zero_low_nine_output_reverse_zero"].every(n=>header(P.dual_nine_original.body,n)===header(P.dual_nine_selected.body,n)),"Only the separately reviewed redundant decide was removed.");
 ck("raw_fifth111_ports_and_edge",raw.includes("a = 10 ∧ b = 2 ∧ c = 5 ∧ x = 1 ∧ y = 1 ∧ z = 1")&&raw.includes("by_cases hC8 : c ≤ 8")&&raw.includes("have hC9 : c = 9"),"Same old G10 R4<=9, including edge9.");
 ck("raw_sixth_quotient_edges",raw.includes("by_cases hNine : b = 9")&&raw.includes("by_cases hNine : c = 9")&&raw.includes("have hBQuot : b / 10 = 1")&&raw.includes("have hCQuot : c / 10 = 1"),"No omitted quotient-zero boundary.");
 ck("raw_sixth_exact_profile",raw.includes("a = 17 ∧ b = 16 ∧ c = 13 ∧ g = 6 ∧ x = 1 ∧ y = 1 ∧ z = 0"),"Upper17 and G5 in6/15 select same reflectedU6=1.");
 ck("three_flat_balances_and_low_carries",["next_column_no_overflow u L 5","next_column_no_overflow v L 5","next_column_no_overflow r L 5","hRL5 : carry r 5 = 0","hUL6 : carry u 6 = 1"].every(x=>raw.includes(x)),"Original supplied u/v/r rows.");
 ck("terminal_prefix_without_head_assumption",term.includes("hE3 : e 3 = carry g 3")&&term.includes("hEL4 : carry e 4 = 0")&&term.includes("hBL4 : carry b 4 = 0")&&term.includes("hE4 : e 4 = 4")&&!header(term,"physical_ten_twelve_sixth_terminal_ports").includes("g 0"),"Ordinary carry3 bounded but not fixed without proof.");
 ck("terminal_both_reverse5_from_lowD4",term.includes("hEB5Bound hBB5Bound hB4 hD4Emit hD4")&&term.includes("four_low_terminal_carries"),"The exact supplied final D4 emission.");
 ck("terminal_E5_nine_and_G5_cases",term.includes("have hE12 : e ≤ 12")&&term.includes("have hB9 : 9 ≤ b")&&term.includes("e = 9 ∧ z = 1 ∧ (a = 6 ∨ a = 15)"),"Both G5 alternatives retained before upstream contradiction.");
 ck("terminal_exact_width_and_delay_indices",["folded_delay_update g N 2 h2N","folded_delay_update g N 3 h3N","folded_delay_update g N 4 h4N","folded_carry_transition e (N + 1) 5","folded_carry_transition b (N + 1) 5"].every(x=>term.includes(x)),"N,N+1,N+1, same coordinate5 and following reflected6.");
 ck("same_original_six_witness",act.includes("⟨a, K, e, J, ancestorB, H, hSame, hGrow⟩ := hStrong.2")&&act.includes("hHistory hSelected.2.1 hK6 hU4"),"Same original Q/S/B/U witnesses.");
 ck("actual_derived_widths",act.includes("hWidths.2.2.1")&&act.includes("hWidths.2.2.2")&&act.includes("hWL : W = L")&&act.includes("hZW : Z = W + 1"),"No added age or active-width premise.");
 ck("whole_U_G_and_G_D_maps",act.includes("hPrevious.1.1.1.2.1 5 h5W")&&act.includes("hPrevious.2.1.2.2.1 4 h4Z")&&act.includes("hLow4 : columnSum d Z 4 ≤ 9 := hBase.2.2.2.2.1"),"Original map at5 and original global bound at4.");
 ck("same_U_reverse6_contradiction",act.includes("hWindow.2.2.1 hRawG5")&&act.includes("hZero : carry u (L - 6) = 0 := hWindow.2.2.2 hU5")&&act.includes("Nat.zero_ne_one (hZero.symm.trans hUB6)"),"No witness or clock substitution.");
 ck("no_placeholders_or_added_axioms",Object.values(S).every(x=>!x.body.match(/\b(sorry|admit)\b|^\s*axiom\s/m)),"No unproved replacement.");
 ck("review_execution_scope",I.native_calls===0&&I.parser_calls===0&&I.enumeration_calls===0&&I.accepted_rebuilds===0&&I.accepted_replays===0,"Data-only independent review.");
 return{schema:"p196.g10-twelve-independent-first.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,pass:checks.every(x=>x.pass),native_calls:0,parser_calls:0,enumeration_calls:0};
}
