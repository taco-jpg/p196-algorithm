function checkEarlier(input,U,D){
 const rows=[],check=(name,ok)=>rows.push({name,pass:!!ok}),body=k=>input.pool[input.roles[k]].body,norm=x=>x.replace(/\s+/g," ").trim();
 check("whole_input_identities",Object.values(input.pool).every(x=>{const r=U.rawIdentity(U.utf8Encode(x.body));return r.computed_git_blob===(x.record.computed_git_blob||x.record.git_blob)&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256;}));
 const c=input.construction,src=body("source"),aud=body("audit"),d=D(src,c.theorem),parent=D(body("parent_source"),"global_not_nine_three_nongrowing_zero_ten_seven_midpoint_fringe");
 check("original_eight_interface",JSON.stringify(d.args)===JSON.stringify(["t","ell","W","d","e","g","hCommon","hK3"]));
 check("whole_parent_and_appended_type",norm(d.result)===norm("("+parent.result+") ∧\n"+input.parent_selected.selected+c.appended_result));
 const chunks=aud.split(/\nexample /).slice(1);check("two_full_audits",chunks.length===2);
 const exams=chunks.map((x,i)=>D("theorem audit"+i+" "+x,"audit"+i));
 check("full8_audit_type",exams[0].args.length===8&&norm(exams[0].type)===norm(d.type));
 check("full17_audit_complete_result",exams[1].args.length===17&&norm(exams[1].result)===norm(input.selected_result)&&exams[1].result.length>6000);
 check("ordered_selected_application",aud.includes(".2\n    p L hHistory hEleven hcU hcT hcR hZero hGTen"));
 const proof=d.proof,a="have hParent := global_not_nine_three_nongrowing_zero_ten_seven_midpoint_fringe",b="have hParent := Direct196Nongrowth.K3NotNineThreeNongrowingZeroTenSevenMidpointFringe.global_not_nine_three_nongrowing_zero_ten_seven_midpoint_fringe";
 check("literal_qualified_proof",norm(proof)===norm(c.new_proof.replace(a,b)));
 const names=input.parent_selected.names,flat=proof.replace(/\s/g,""),tuple=names.join(",");
 check("same_76_intake_and_return",names.length===76&&flat.includes("obtain⟨"+tuple+"⟩:=")&&flat.includes("refine⟨"+tuple+",?_⟩"));
 check("actual_canonical_constructor",proof.includes("numeric196_width_bounds (t-8)")&&proof.includes("canonical_admissible (orbit 196 (t-8)) b K hb")&&!proof.includes("valid_word_realizable"));
 check("same_a_bounded_join",proof.includes("(orbit 196 (t-7)) bNext a (nextWidth B K) N hbNext ha")&&proof.includes("(hBNext i hiNext).symm.trans (hSameColumns i hiNext)"));
 check("unconditional_prefix_zero",proof.includes("child_ten_six_or_fifteen_four_nongrowth B K hB hK3 hOut0 hOut1 hOut2")&&proof.indexOf("child_ten_six_or_fifteen_four_nongrowth")<proof.indexOf("intro hSeven hMinimal")&&proof.includes("simpa only [nextWidth,hZeroB,if_true] using hNextWidth"));
 check("both_prefix_phases",["(hBToA 0 h0N).trans hAZero","(hBToA 1 h1N).trans hSix.1","(hBToA 1 h1N).trans hFifteen.1","(hBToA 2 h2N).trans hATwo"].every(x=>proof.includes(x)));
 check("same_j_even_inverse",proof.includes("(hBToA j hjN).trans hMid.2.1")&&proof.includes("nongrowing_even_middle_seventeen B K j hB hKWidth hZeroB hTarget"));
 check("numeric_bounds_preserved",proof.includes("b,K,hb,hK29,hB,hNextWidth,hKN,hZeroB,hBToA,hKLower,hKUpper")&&c.appended_result.includes("(t-8)+11≤4*K ∧ 2*K≤(t-8)+7")&&c.appended_result.includes("14≤j ∧ K=2*j+2"));
 check("four_helpers_public_no_solver_hole",Array.from(src.matchAll(/^private theorem /gm)).length===4&&!/(?:\bomega\b|\bsorry\b|\badmit\b|native_decide)/.test(proof)&&!/^\s*axiom\s/m.test(src));
 const apis=[["prefix_source","child_ten_six_or_fifteen_four_nongrowth",7],["even_source","nongrowing_even_middle_seventeen",7],["canonical_provider","canonical_columns_agree",7],["foundation","representation_next",6],["foundation","numeric196_width_bounds",1]];
 check("supplier_arities",apis.every(([k,n,a])=>D(body(k),n).args.length===a));
 const inv=JSON.parse(body("inverse"));check("full_creation_inverse",inv.stages.every(s=>{const a=inv.bodies[s.before].body,b=inv.bodies[s.after].body,t=s.span;return a.slice(t.start,t.start+t.from.length)===t.from&&a.slice(0,t.start)+t.to+a.slice(t.start+t.from.length)===b&&b.slice(0,t.start)+t.from+b.slice(t.start+t.to.length)===a;}));
 check("first_qualification_history",JSON.parse(body("first")).source.computed_git_blob==="da91babfe97d9c7122afb4c9022010209efb7d80"&&JSON.parse(body("correction")).new_source.computed_git_blob===input.roles.source);
 return {status:rows.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FAIL",invocations:1,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,native_calls:0,ancestor_or_supplier_replays:0};
}
