function inspect(I,H){
 function header(s,n){const st=s.indexOf("theorem "+n),a=st+("theorem "+n).length,b=s.indexOf(" := by\n",a);if(st<0||b<0)throw Error(n);return s.slice(a,b);}
 function split(h){let d=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))d++;if(")]}".includes(h[i]))d--;if(h[i]===":"&&d===0)return{params:h.slice(0,i).trimEnd(),result:h.slice(i+1)};}throw Error("type");}
 function arity(h){const p=split(h).params;let d=0,st=0,n=0;for(let i=0;i<p.length;i++){if(p[i]==="("){if(d===0)st=i+1;d++;}else if(p[i]===")"){d--;if(d===0)n+=p.slice(st,i).split(":")[0].trim().split(/\s+/).length;}}return n;}
 function def(s,n){const st=s.indexOf("def "+n+" "),a=s.indexOf(": Prop :=",st)+": Prop :=".length,b=s.indexOf("\n\n",a);if(st<0||a<9||b<0)throw Error("def "+n);return s.slice(a,b).trim();}
 function examples(s){const ans=[];let p=0;while(true){const st=s.indexOf("\nexample",p);if(st<0)break;const a=st+8,m=/ :=(?: by)?\n/.exec(s.slice(a));if(!m)throw Error("audit");const b=a+m.index;ans.push(s.slice(a,b));p=b+m[0].length;}return ans;}

 const B=I.bodies,S=B.source.body,A=B.audit.body,P=B.parent.body,PA=B.parent_audit.body,N=B.nine_fourth.body,G=B.global_low.body;
 const sh=header(S,"actual196000_terminal100_seven_global_excluded"),ph=header(P,"actual196000_terminal100_seven_excluded");
 const ss=split(sh),ps=split(ph),ae=examples(A),pe=examples(PA);
 const removed="    (hD3 : columnSum d Z 3 ≤ 9)\n";
 const checks=[],add=(id,pass,detail)=>checks.push({id,pass:Boolean(pass),detail});
 add("all_complete_inputs_exact",Object.values(B).every(v=>{const h=H(v.body);return h.git_blob===v.identity.git_blob&&h.bytes===v.identity.bytes&&h.sha256===v.identity.sha256;}),Object.keys(B));
 add("single_public22_endpoint",(S.match(/^theorem /gm)||[]).length===1&&arity(sh)===22,arity(sh));
 add("original23_parent_arity",arity(ph)===23,arity(ph));
 add("only_D3_parameter_removed",ps.params.replace(removed,"")===ss.params&&ps.params.split(removed).length===2,{old:ps.params.length,new:ss.params.length});
 add("entire_named_conclusion_literal",ps.result===ss.result,ss.result.length);
 add("one_complete_expanded_audit",ae.length===1&&pe.length===1&&arity(ae[0])===22,ae.length);
 add("entire_expanded_conclusion_literal",split(ae[0]).result===split(pe[0]).result,split(ae[0]).result.length);
 add("expanded_audit_parameters_literal",split(ae[0]).params===ss.params,"Complete22 parameters.");
 const expected=PA.replaceAll("Earlier000Terminal100SevenExcluded","Earlier000Terminal100SevenGlobalExcluded").replaceAll("actual196000_terminal100_seven_excluded","actual196000_terminal100_seven_global_excluded").replace(removed,"").replace("hlater hD2 hD3 hpal","hlater hD2 hpal");
 add("whole_audit_exact_inverse",expected===A,"Only module/endpoint renames and the removed D3 binder/argument.");
 add("original21_NineFourth_API",arity(header(N,"actual196000_terminal100_nine_fourth_profile"))===21&&split(header(N,"actual196000_terminal100_nine_fourth_profile")).result.includes("TerminalThirdNineContract T L W Z p g d ∧"),"No D3 premise.");
 add("same_accepted_contract_projection",S.includes("T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2).1"),"Exact SAME p/g/d and original21.");
 add("same_final_mode_derived",S.includes("hlater T (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 8) hT)\n      (by decide : 0 < 3)) (Nat.le_refl T) d Z hd"),"T-3<T from0<T and3>0.");
 add("accepted_global_APIs",arity(header(G,"terminal_contract_four_active"))===8&&arity(header(G,"terminal_fourth_low_of_global_hit"))===11,"Complete8/11 APIs.");
 add("same_global_D_hit",S.includes("terminal_fourth_low_of_global_hit\n    T L W Z p g d hd hContract hFlat hpal"),"No alternate canonical D or palindrome.");
 add("active3_from_original_width",S.includes("h4Z : 4 < Z := terminal_contract_four_active T L W Z p g d hContract")&&S.includes("hLow.1 3 (Nat.lt_trans (by decide : 3 < 4) h4Z)"),"Active3 derived without a width premise.");
 add("same_parent_call_with_derived_D3",S.includes("T L W Z p g d hT hp hg hd hL hu0 hcU hcV hcR hG hG1 hcG hlater hD2 hD3Derived hpal"),"Original23 provider call, only its missing premise supplied by proof.");
 add("no_new_premise_or_witness",!ss.params.includes("hD3")&&!ss.params.includes("hD4")&&!ss.params.includes("hGlobal")&&!S.slice(S.indexOf(" := by\n")).includes("obtain ⟨"),"No replacement existential witnesses.");
 const receipt=JSON.parse(B.global_acceptance.body);
 add("GlobalLow_original_acceptance",receipt.status==="PASS"&&receipt.source.identity.git_blob===B.global_low.identity.git_blob&&receipt.audit.identity.git_blob===B.global_audit.identity.git_blob&&receipt.stages.length===3&&receipt.stages.every(x=>x.returncode===0)&&receipt.object.identity.git_blob==="98746c994d1178c70e01edfe45b299a3b9a65d14","Original successful stages only.");
 const n=I.nine_original195.entry;
 add("NineFourth_original195_binding",n.module==="P196.Direct196Nongrowth.Earlier000Terminal100NineFourth"&&n.members.source.identity.git_blob===B.nine_fourth.identity.git_blob&&n.members.audit.identity.git_blob===B.nine_audit.identity.git_blob&&n.members.object.identity.git_blob==="801de315843db0726debc0e49e5c2863145fe3c2"&&!n.recompiled&&!n.replayed,I.nine_original195.context.git_blob);
 add("strict_options_and_known_scopes",["set_option autoImplicit false","set_option Elab.async false","set_option maxHeartbeats 400000"].every(x=>S.includes(x)&&A.includes(x))&&["Earlier000SecondColumn","Earlier000TenNineThirdScalar","Earlier000NineFourthScalar"].every(x=>A.includes("open P196.Direct196Nongrowth."+x)),"Expanded inherited symbols are scoped.");
 add("no_new_axiom_or_placeholder",![S,A].some(x=>/(^|\s)(sorry|admit|axiom|unsafe)\b/m.test(x)),"Source-only complete proofs.");
 add("full_axiom_selector",A.includes("#print axioms P196.Direct196Nongrowth.Earlier000Terminal100SevenGlobalExcluded.actual196000_terminal100_seven_global_excluded"),"Exact new public endpoint.");
 add("no_solver_in_new_proof",!/\b(omega|linarith|nlinarith|native_decide)\b/.test(S.slice(S.indexOf(" := by\n"))),"Only existing supplier calls and direct Nat inequalities.");
 add("native_pending_explicit",I.parent_native_status==="PENDING"&&JSON.parse(B.selection.body).parent_native_status==="PENDING"&&I.child_native_calls===0&&I.lean_parser_calls===0&&I.candidate_edits===0,"No accepted status inferred for new or pending parent source.");
 return {schema:"p196.g7-original21-plus-hit22.independent-first.v1",status:checks.every(x=>x.pass)?"NO_STATIC_SOURCE_API_DEFECT_FOUND":"SOURCE_COMPARISON_FAILURE_RETAINED",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,native_calls:0,lean_parser_calls:0,candidate_edits:0};
}
