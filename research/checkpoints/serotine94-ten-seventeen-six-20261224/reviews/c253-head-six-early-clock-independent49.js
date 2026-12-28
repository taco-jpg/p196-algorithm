function review(I,U,H){
 const checks=[],ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const id=(raw,p)=>typeof raw==="string"&&U.git(raw)===p.blob&&U.bytes(raw)===p.bytes&&U.sha256(raw)===p.sha256;
 const samePin=(a,b)=>!!a&&!!b&&a.blob===b.blob&&a.bytes===b.bytes&&a.sha256===b.sha256,n=s=>s.replace(/\s+/g," ").trim();
 for(const [k,a] of Object.entries(I))ck(k+" complete immutable identity",id(a.raw,a.pin));
 const C=JSON.parse(I.subject.raw),R=JSON.parse(I.recipe.raw),V=JSON.parse(I.time4_peer.raw),P=JSON.parse(I.basis.raw);
 const S=I.source.raw,A=I.audit.raw,D=H.declarations(S),pub=D.find(x=>x.raw.startsWith("theorem ")),priv=D.find(x=>x.name==="actual196_five_outer_lower");
 const ctx=C.complete_source_context,M=new Map(ctx.map(x=>[x.module,x])),apis=C.complete_called_public_interfaces;
 ck("standalone selected source and audit match complete contract",S===C.complete_source&&A===C.complete_audit&&samePin(C.source,I.source.pin)&&samePin(C.audit,I.audit.pin));
 ck("exact one private full3 helper and one public full7",D.length===2&&H.inputs(priv.header).length===3&&H.inputs(pub.header).length===7&&priv.raw.startsWith("private theorem "));
 ck("public caller retains all seven original inputs",U.eq(H.inputs(pub.header),["t","d","L","hcan","lateClock","fitFive","headSix"])&&pub.header===C.public_interfaces[0].complete_source_header);
 ck("complete source and audit types agree",n(A.slice(A.indexOf("example"),A.indexOf(":=")))===n(C.public_interfaces[0].complete_audit_header)&&n(pub.header.slice(pub.header.indexOf("(")))===n(C.public_interfaces[0].complete_type));
 ck("ordered full7 audit application and qualified query are exact",n(A).includes(n(C.public_interfaces[0].complete_audit_application))&&A.includes(C.public_interfaces[0].qualified_axiom_query));
 ck("strict source has no proof holes extra resource options or native tactic",!/\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b|^axiom /m.test(S)&&!/maxHeartbeats|maxRecDepth/.test(S)&&U.eq([...S.matchAll(/^set_option .*$/gm)].map(x=>x[0]),["set_option autoImplicit false","set_option Elab.async false"]));
 ck("exact canonical target is orbit(t-21) with retained24 width5 head6",n(pub.header).includes("(hcan : Canonical (orbit 196 (t - 21)) d L) (lateClock : 24 ≤ t) (fitFive : 5 ≤ L) (headSix : columnSum d L 0 = 6) : 27 ≤ t"));
 ck("only the three early cases are eliminated",pub.raw.includes("by_cases late : 27 ≤ t")&&pub.raw.includes("have cases : t = 24 ∨ t = 25 ∨ t = 26 := by omega")&&pub.raw.includes("rcases cases with clock24 | clock25 | clock26"));
 ck("time24 transports the SAME d L to index3",n(pub.raw).includes(n("have index : t - 21 = 3 := by omega\n      have atThree : Canonical (orbit 196 3) d L := by\n        simpa only [index] using hcan")));
 ck("time24 uses the exact accepted third first_steps projection",pub.raw.includes("DecimalQuantitativeMass.decimalLength_of_canonical\n        (orbit 196 3) d L atThree")&&pub.raw.includes("rw [Lychrel196.first_steps.2.2] at width"));
 const foundation=M.get("P196.Foundations.LychrelDigitSums"),fd=H.declarations(foundation.complete_text);
 const first=fd.find(x=>x.name==="first_steps"),length=fd.find(x=>x.name==="decimalLength");
 ck("accepted first_steps projection is exactly orbit1963=7436",n(first.header)==="theorem first_steps : orbit 196 1 = 887 ∧ orbit 196 2 = 1675 ∧ orbit 196 3 = 7436");
 ck("decimalLength is the declared executable base10 length",length.raw.includes("if h : n = 0 then 0 else decimalLength (n / 10) + 1")&&pub.raw.includes("have fixedWidth : DecimalQuantitativeMass.decimalLength 7436 = 4 := by\n        decide"));
 let k=7436,len=0;while(k>0){k=Math.floor(k/10);len++;}
 ck("closed numeral width is four without any orbit iteration",len===4&&pub.raw.includes("rw [fixedWidth] at width\n      omega"));
 ck("time25 uses the SAME canonical target and exact public full3",n(pub.raw).includes(n("have atFour : Canonical (orbit 196 4) d L := by\n        simpa only [index] using hcan\n      have head := actual196_four_outer d L atFour\n      omega")));
 ck("time26 uses the SAME canonical target and private lower bound",n(pub.raw).includes(n("have atFive : Canonical (orbit 196 5) d L := by\n        simpa only [index] using hcan\n      have lower := actual196_five_outer_lower d L atFive\n      omega")));
 ck("private helper chooses exactly one positive canonical time4 predecessor",n(priv.raw).includes(n("obtain ⟨e, W, he⟩ := canonical_exists\n    (orbit 196 4) (orbit_positive 196 (by decide) 4)"))&&(priv.raw.match(/\bcanonical_exists\b/g)||[]).length===1&&!pub.raw.includes("canonical_exists"));
 ck("actual time4 source head is obtained by the existing full3 endpoint",priv.raw.includes("have head := actual196_four_outer e W he"));
 ck("source admissibility and nongrowth use the same e W",n(priv.raw).includes(n("NormalizationBridge.canonical_admissible\n    (orbit 196 4) e W he"))&&n(priv.raw).includes(n("NormalizationBridge.outer_small_no_overflow\n    (columnSum e W) W ha small"))&&priv.raw.includes("have small : columnSum e W 0 ≤ 8 := by omega"));
 ck("physical edge attaches exactly the supplied time5 d L",priv.raw.includes("have edge := physical_step_of_orbit 196 4 e d W L he hcan")&&n(priv.raw).includes(n("physical_nongrowth\n    (columnSum e W) (columnSum d L) W L 0 edge ha noGrowth positive")));
 const adm=fd.find(x=>x.name==="Admissible");
 ck("Admissible projections supply positivity and the coefficient function",adm.raw.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18)")&&priv.raw.includes("have positive := ha.1")&&priv.raw.includes("carry_bounded (columnSum e W) W ha.2.2.1"));
 ck("reflected carry is bounded at the source index W-1",n(priv.raw).includes(n("have highBit := carry_bounded (columnSum e W) W ha.2.2.1\n    (W - 1) (by omega)")));
 ck("low carry zero and reflected index simplification are explicit",priv.raw.includes("have lowZero : carry (columnSum e W) 0 = 0 := rfl")&&priv.raw.includes("simp only [Nat.sub_zero, head, lowZero, Nat.add_zero] at emitted"));
 ck("both possible reflected carries emit at least eight",U.eq([0,1].map(bit=>({bit,head:4%10+(4+bit)%10})),C.arithmetic.high_carry_cases)&&C.arithmetic.high_carry_cases.every(x=>x.head>=8));
 ck("no new numerical orbit computation or unbounded census occurs",R.inputs.new_numeric_orbit_evaluation===false&&!/orbit .*:= by\s*(native_decide|decide)/.test(S)&&!/\[.*7436.*\]/.test(priv.raw));
 ck("exactly one new local canonical choice and physical map",R.inputs.new_canonical_choices===1&&R.inputs.new_physical_edges===1&&(priv.raw.match(/\bphysical_step_of_orbit\b/g)||[]).length===1&&!pub.raw.includes("physical_step_of_orbit"));
 for(const api of apis){
  const rec=M.get(api.module);
  ck("exact public API "+api.name,samePin(rec.pin,api.source)&&H.declarations(rec.complete_text).some(d=>d.name===api.name&&d.header===api.complete_header));
 }
 ck("all five complete source identities are exact",ctx.length===5&&ctx.every(x=>id(x.complete_text,x.pin)));
 const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 ck("all literal imports and sole direct supplier match",ctx.every(x=>U.eq(imports(x.complete_text),x.direct_imports))&&U.eq(imports(S),["P196.Direct196Nongrowth.FiveFourElevenActualClockBoundary"]));
 const edges=ctx.flatMap(x=>x.direct_imports.filter(m=>M.has(m)).map(to=>({from:x.module,to}))),external=ctx.flatMap(x=>x.direct_imports.filter(m=>!M.has(m)).map(to=>({from:x.module,to})));
 ck("complete5-node5-edge graph is closed",edges.length===5&&U.eq(edges,C.literal_import_graph.internal_edges)&&U.eq(external,C.literal_import_graph.external_edges)&&external.length===1&&external[0].to==="Std");
 ck("all four existing provider records remain literal to reviewed actual106",C.provider_conservation.length===4&&C.provider_conservation.every(x=>{const r=M.get(x.module),p=P.complete_source_context.find(y=>y.module===x.module);return U.eq(r,p)&&U.sha256(U.canonical(r))===x.hash;}));
 const time4=M.get("P196.Direct196Nongrowth.FiveFourElevenActualClockBoundary");
 ck("exact time4 prior independent45 is authenticated",samePin(V.selected_source,time4.pin)&&V.complete_source===time4.complete_text&&V.result.check_count===45&&V.result.all_checks_pass&&V.source_corrections.length===0&&V.reviewer_id==="verification_route");
 ck("historical time4 status is preserved without new admission inference",time4.status==="SOURCE_ONLY_NOT_RUN"&&C.native44_provider_authority.time_four.includes("genuine combined intake pending"));
 ck("new public theorem claims only a conditional clock strengthening",C.scope.explicit_inputs===7&&C.scope.global_descent===false&&C.native.status==="NOT_RUN"&&!/False|Canonical.*∃/.test(pub.header));
 const ep=(new Function(R.complete_endpoint_parser+";return endpointRecords;"))(),author=(new Function(R.complete_checker))()(R.inputs,U,ep);
 ck("AUTHOR19 reproduces exactly with separate credit",author.author_checks===19&&author.all_checks_pass&&U.eq(author,R.expected_result)&&U.eq(author,C.construction.author_result)&&id(U.canonical(author),C.construction.author_result_pin));
 return {schema:"P196_C253_HEAD6_EARLY_CLOCK_INDEPENDENT_REVIEW_V1",reviewer:"/root/boundary_physical",status:checks.every(x=>x.pass)?"GENUINE_SOURCE_API_PASS_NATIVE_PENDING":"FINDINGS",subject:I.subject.pin,source:C.source,audit:C.audit,checks,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,authorship:{source_author:"/root",time4_supplier_author:"/root/boundary_physical",time4_independent_authority:I.time4_peer.pin,author19_credit:"SEPARATE_NOT_RECOUNTED"},native:"NOT_RUN",actions:{original_endpoint:false,ordinary_original_log:false,object_archive:false,native:false,ref:false,control:false}};
}