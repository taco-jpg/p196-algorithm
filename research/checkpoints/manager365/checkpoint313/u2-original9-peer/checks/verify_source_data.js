function verify(I,P,H){
 const checks=[];function ck(name,passed,detail){checks.push({name,passed:!!passed,detail});}
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 const A=I.api,S=I.actual,C=I.core,B=I.parent;
 const sources={[I.actualIdentity.git_blob]:S,[I.coreIdentity.git_blob]:C};
 for(const d of A.public){const s=sources[d.owner.git_blob];ck(d.name+":owner",typeof s==="string");if(typeof s!=="string")continue;const p=P.apiDecl(s,d.name,d.owner);for(const k of ["header","binders","type","body","qualified"])ck(d.name+":"+k,p[k]===d[k]);ck(d.name+":ordered_args",JSON.stringify(p.args)===JSON.stringify(d.args));}
 const names=[...P.scanLean(S).matchAll(/^(?:def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 ck("exact_four_actual_declarations",JSON.stringify(names)===JSON.stringify(A.public.slice(4).map(x=>x.name)));
 ck("actual_ordered_arguments29",A.public.slice(4).reduce((s,d)=>s+d.arity,0)===29);
 ck("combined_arguments57",A.public.reduce((s,d)=>s+d.arity,0)===57);
 ck("no_bypass_tokens",!/\b(sorry|admit|axiom|native_decide|unsafe|opaque)\b/.test(P.scanLean(S)));
 ck("autoImplicit_false",S.includes("set_option autoImplicit false"));ck("async_false",S.includes("set_option Elab.async false"));
 ck("two_exact_imports",JSON.stringify([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.TwoEntryTenSeventeenTwoAcceptedAncestorPorts","P196.Direct196Nongrowth.TwoEntryActualTenAcceptedPrefix"]));
 const endpoint=P.apiDecl(S,"retain_same_two_accepted_ports",{}),oldend=P.apiDecl(B,"retain_same_accepted_prefix",{});
 ck("original_nine_binders_literal",endpoint.binders===oldend.binders);ck("original_nine_record_literal",endpoint.binders===A.original_nine);ck("original_nine_order",JSON.stringify(endpoint.args)===JSON.stringify(["t","P","d","p","g","ht","old","fourth","start"]));
 for(const[n,p,prefix,tail]of [
 ["TenTwoAcceptedPortsAt","TenAcceptedPrefixAt","TenAcceptedPrefixAt t W P w d p g ∧ "," ∧ (columnSum w W 4 = 17 → columnSum u U 5 = 2 → wordPrefix (columnSum a L) 6 = [10,18,9,12,1,9] ∧ ActualAcceptedSixHistory (t - 9) L a)"],
 ["ActualTenTwoAcceptedPortsHistory","ActualTenAcceptedPrefixHistory","ActualTenAcceptedPrefixHistory t P d p g ∧ "," ∧ (columnSum w W 3 = 10 → TenTwoAcceptedPortsAt t W P w d p g)"]]){
 const nd=P.apiDecl(S,n,{}),pd=P.apiDecl(B,p,{});ck(n+":full_parent_with_exact_addition",norm(nd.body)===prefix+norm(pd.body)+tail);}
 const pubs=P.assertionBlocks(I.publicAudit);ck("public_audit8_blocks",pubs.length===8);
 for(const d of A.public){const expected=norm(P.publicExample(d));ck("full_public_contract:"+d.name,pubs.filter(b=>norm(b)===expected).length===1);}
 const all=P.assertionBlocks(I.fullAudit);ck("full_191_blocks",all.length===191);ck("full_prints191",[...I.fullAudit.matchAll(/^#print axioms /gm)].length===191);
 ck("complete_audit_reconstruction",I.fullAudit===P.combine([I.parentAudit,I.publicAudit,I.additionalAudit]));
 const counts=all.map(b=>{const h=b.slice(0,P.topAssign(b)).replace(/^example\s*/,"");const c=P.topColon(h);return P.binderArgs(h.slice(0,c).trim()).length;});
 ck("full_1409_ordered_argument_binders",counts.reduce((s,n)=>s+n,0)===1409,{observed:counts.reduce((s,n)=>s+n,0)});
 const body=norm(P.apiDecl(S,"enrich_same_two_accepted_ports",{}).body);
 for(const[topic,text]of [["q4_true_split","rcases next with eight | seventeen"],["r5_same_small_split","rcases (small q17).1 with one | two"],["join_final_disjunction","rcases joined.2.2.2.2.2.2 with zero | one"],["join_b1_subcases","rcases one.2.2.2 with low | high"],["aTail_exact_low_projections","exact ⟨low.1, low.2.2.2.1⟩"],["same_core_call","actual_accepted_six_history (t - 9) L a (by omega) ha six"],["retained_parent_first","exact ⟨retained, oldBoundary"],["same_witness_reconstruction","r, M, hr, stepR, widthR, mapR, a, L, ha, stepA, widthA, mapA, ports"]])ck(topic,body.includes(text));
 ck("parent_endpoint_called_once",(S.match(/:= retain_same_accepted_prefix t P d p g ht old fourth start/g)??[]).length===1);
 ck("new_core_called_once",(S.match(/actual_accepted_six_history \(t - 9\) L a/g)??[]).length===1);
 for(const[x,id]of [[I.actual,I.actualIdentity],[I.core,I.coreIdentity],[I.parent,I.parentIdentity]]){const h=H.ident(x);ck("selected_full_identity:"+id.git_blob,JSON.stringify(h)===JSON.stringify(id));}
 ck("additional_exact_same_history_definition",norm(P.assertionBlocks(I.additionalAudit)[0])===norm(P.publicExample(A.additional_imported[0])));
 return {schema:"p196.manager365.u2-original9.independent-source-checks.v1",status:checks.every(x=>x.passed)?"PASS_DATA_API_ONLY_NOT_LEAN":"REVIEW_OBSERVER_OR_CANDIDATE_FAILURE",checks,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),total:checks.length,native:0,reader_reused:"Whole-read generic lean_text_reader b1d61deb; independently executed; source judgement remains separate."};
}
