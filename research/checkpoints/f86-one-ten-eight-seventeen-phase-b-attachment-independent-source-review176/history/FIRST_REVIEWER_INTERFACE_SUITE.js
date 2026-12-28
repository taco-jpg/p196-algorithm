function interfaces(files,H,remote,check,parse,typesHelper){
const {strip,splitTop,args}=typesHelper,ds=p=>parse(files[p]),last=p=>ds(p).at(-1),json=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),normal=s=>s.replace(/\s+/g," ").trim();
const fpEq=(a,b)=>["bytes","sha256","git_blob_sha1","mode"].every(k=>a[k]===b[k]);
const generic="draft/OneTenEightSeventeenFullPhaseBExit.lean",ga="draft/OneTenEightSeventeenFullPhaseBExitAudit.lean",actual="draft/SeventeenOneU26OneVariablePhaseBExit.lean",aa="draft/SeventeenOneU26OneVariablePhaseBExitAudit.lean";
const pg="reference/ParentSource/OneTenEightSeventeenFullPhase.lean",pga="reference/ParentSource/OneTenEightSeventeenFullPhaseAudit.lean",pa="reference/ParentSource/SeventeenOneU26OneVariablePhaseExit.lean",paa="reference/ParentSource/SeventeenOneU26OneVariablePhaseExitAudit.lean";
const g=last(generic),gl=last(ga),a=last(actual),al=last(aa),gp=last(pg),gap=last(pga),ap=last(pa),aap=last(paa),composition=json("SOURCE_COMPOSITION.json"),types=json("PUBLIC_TYPES.json");
for(const [p,n]of [[generic,31],[ga,31],[actual,50],[aa,50]]){const d=last(p);
check("single_public_declaration:"+p,ds(p).length===1&&!d.private);
check("argument_count:"+p,args(d.telescope).length===n,{arity:n});
check("no_proof_escape:"+p,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(files[p]));
check("explicit_elaboration_options:"+p,files[p].includes("set_option autoImplicit false")&&files[p].includes("set_option Elab.async false"));}
for(const[x,p,label]of [[g,gp,"generic_source"],[gl,gap,"generic_literal"]]){const parts=splitTop(x.type,"∧"),newBody=strip(parts[1]);
check(label+"_unchanged_telescope",x.telescope===p.telescope);
check(label+"_two_top_conjuncts",parts.length===2);
check(label+"_entire_parent_first_conjunct",strip(parts[0])===p.type.trim());
check(label+"_same_complete_selected_witness",newBody.startsWith(p.type.trim()+" ∧"));
const tail=newBody.slice(p.type.trim().length+2).trim(),guard=splitTop(strip(tail),"→");check(label+"_conclusion_guard",guard.length===2&&strip(guard[0])==="P j=8 ∨ P j=17");}
for(const[x,p,label]of [[a,ap,"actual_source"],[al,aap,"actual_literal"]]){const xp=splitTop(x.type,"→"),pp=splitTop(p.type,"→"),xc=splitTop(strip(xp.at(-1)),"∧"),pc=splitTop(strip(pp.at(-1)),"∧"),xt=splitTop(strip(xc[1]),"→"),pt=splitTop(strip(pc[1]),"→");
check(label+"_unchanged_telescope",x.telescope===p.telescope);
check(label+"_exact_twelve_leading_guards",xp.length===13&&pp.length===13&&eq(xp.slice(0,12),pp.slice(0,12)));
check(label+"_two_top_conjuncts",xc.length===2);
check(label+"_entire_parent_first_conjunct",strip(xc[0])===strip(pp.at(-1)));
check(label+"_exact_five_later_guards",xt.length===6&&pt.length===6&&eq(xt.slice(0,5),pt.slice(0,5)));
check(label+"_same_complete_selected_witness",xt.at(-1).startsWith(pt.at(-1)+" ∧"));
const tail=xt.at(-1).slice(pt.at(-1).length+2).trim(),guard=splitTop(strip(tail),"→");check(label+"_conclusion_guard",guard.length===2&&strip(guard[0])==="P j=8 ∨ P j=17");}
const supplier=last("reference/PhaseB/EightSeventeenExitPorts.lean"),sl=last("reference/PhaseB/EightSeventeenExitPortsAudit.lean");
check("supplier_19_arguments",args(supplier.telescope).length===19&&args(sl.telescope).length===19);
const shifted=supplier.type.trim().replace(/\bi\b/g,"j"),shiftedLiteral=sl.type.trim().replace(/\bi\b/g,"j");
check("source_return_template",composition.new_phase_b_result_at_same_j===shifted);
check("expanded_literal_return_template",composition.new_phase_b_literal_result_at_same_j===shiftedLiteral);
function newReturn(x,p,isActual){let old,w;if(isActual){const xp=splitTop(x.type,"→"),pp=splitTop(p.type,"→"),xc=splitTop(strip(xp.at(-1)),"∧"),pc=splitTop(strip(pp.at(-1)),"∧");w=splitTop(strip(xc[1]),"→").at(-1);old=splitTop(strip(pc[1]),"→").at(-1);}else{w=strip(splitTop(x.type,"∧")[1]);old=p.type.trim();}return strip(splitTop(strip(w.slice(old.length+2).trim()),"→")[1]);}
check("generic_full_supplier_return",newReturn(g,gp,false)===shifted);
check("actual_full_supplier_return",newReturn(a,ap,true)===shifted);
check("generic_full_supplier_literal_return",newReturn(gl,gap,false)===shiftedLiteral);
check("actual_full_supplier_literal_return",newReturn(al,aap,true)===shiftedLiteral);
const phaseArgs=["P","U","W","L","j","hP","hU","hT","hR","hLW","hGrowP","hPU","hP0","hcU","hcT","hcR","(states j after (Nat.le_refl j)).1","phaseB","notNine"];
check("supplier_actual_argument_map",eq(composition.supplier_application_arguments.map(x=>x.supplied),phaseArgs));
check("supplier_formal_argument_map",eq(composition.supplier_application_arguments.map(x=>x.formal),args(supplier.telescope)));
const call="exact P196.Research.EightSeventeenExitPorts.same_eight_seventeen_non_nine_exit_ports "+phaseArgs.join(" ");
for(const[d,label]of [[g,"generic"],[a,"actual"]]){
check(label+"_exact_supplier_call",normal(d.proof).endsWith(call));
check(label+"_single_parent_application",(d.proof.match(/have previous :=/g)||[]).length===1);
check(label+"_single_exit_destruct",(d.proof.match(/obtain ⟨j,after/g)||[]).length===1);
check(label+"_same_witness_constructor",d.proof.includes("refine ⟨j,after,ancestorRoom,room,notNine,states,nines,swaps,\n    ancestorAfter,qNotThree,qNotEight,qNotTwelve,qNotSeventeen,phaseA,?_⟩"));
check(label+"_whole_previous_first",d.proof.includes("refine ⟨previous,?_⟩"));
check(label+"_no_new_induction_search",!/\b(induction|omega|decide|aesop|cases|by_contra)\b/.test(d.proof));}
check("actual_existing_selected_j",a.proof.includes(":= previous.2 q4215 q4415 u4 q483 q4910"));
check("generic_exact_parent_call",normal(g.proof).includes("same_complete_two_phase_first_exit "+args(gp.telescope).join(" ")+" refine"));
check("actual_exact_parent_call",normal(a.proof).includes("same_u26_one_variable_phase_first_exit "+args(ap.telescope).join(" ")+" h28 h29 h31 hP31 h32 hQ32 h33 h35 hQ35 hQ36 hQ37 hQ40 refine"));
check("actual_exact_head_copy",files[pa].includes(composition.exact_copied_head_proof)&&a.proof.includes(composition.exact_copied_head_proof)&&fpEq(H.fingerprint(composition.exact_copied_head_proof),composition.exact_copied_head_binding));
check("generic_audit_application",normal(gl.proof)==="by exact P196.Research.OneTenEightSeventeenFullPhaseBExit."+g.name+" "+args(g.telescope).join(" "));
check("actual_audit_application",normal(al.proof)==="by exact P196.Research.SeventeenOneU26OneVariablePhaseBExit."+a.name+" "+args(a.telescope).join(" "));
for(const[k,x,l,paths]of [["generic",g,gl,[generic,ga]],["actual",a,al,[actual,aa]]]){const t=types[k];
check(k+"_metadata_source_type",t.complete_source_type===x.type&&t.full_type===x.type&&t.source_header===x.header);
check(k+"_metadata_literal_type",t.complete_literal_audit_type===l.type&&t.full_literal_type===l.type&&t.audit_header===l.header);
check(k+"_metadata_telescope",t.public_telescope===x.telescope&&eq(t.argument_names,args(x.telescope))&&t.additional_public_premises===0);
check(k+"_metadata_sources",fpEq(t.source_binding,H.fingerprint(files[paths[0]]))&&fpEq(t.audit_binding,H.fingerprint(files[paths[1]])));}
}
