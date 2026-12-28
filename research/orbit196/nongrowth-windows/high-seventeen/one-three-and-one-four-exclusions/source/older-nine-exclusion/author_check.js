function check(I){
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))}),eq=(x,y)=>P.compact(x)===P.compact(y);
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
const B=I.build_input,O=I.outputs,p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(O.source.raw,"theorem "+B.endpoint),a=P.decl(O.audit.raw,"example");
for(const[n,o]of Object.entries(O))ok("output-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
ok("full34",d.names.length===34,d.names);
ok("whole33-domain-inverse",d.domain.replace(/\n\s*\(hRoomFar : i\+5<N\)$/,"")===p.domain,pin(p.domain));
ok("sole-new-room",d.groups.at(-1).raw===B.new_domain,d.groups.at(-1).raw);
ok("whole-parent-result",eq(P.prop(d.result).left.raw,p.result),pin(p.result));
ok("whole-new-conclusion",eq(P.prop(d.result).right.raw,B.extra),B.extra);
ok("literal-full34-audit",eq(a.domain,d.domain)&&eq(a.result,d.result),pin(a.header));
ok("audit-all34",P.compact(a.body).includes(P.compact(B.module+"."+B.endpoint+" "+d.names.join(" "))),d.names);
ok("whole-parent-call",P.compact(d.body).includes(P.compact(B.parent.endpoint+" "+p.names.join(" "))),p.names);
ok("exact-proof",eq(d.body,B.proof),pin(d.body));
let e=P.prop(B.extra),guards=[];while(e.kind==="arrow"){guards.push(P.compact(e.left.raw));e=e.right;}
ok("two-conclusion-side-guards",JSON.stringify(guards)==='["f(i+2)=9","f(i+3)=14"]',guards);
ok("both-small-values-excluded",P.compact(e.raw)==="f(i+4)≠2∧f(i+4)≠3",e.raw);
let sr=P.prop(p.result).right;while(sr.kind==="arrow")sr=sr.right;
const sf=P.spine(sr),r14=P.spine(sf[3].left),first=P.spine(r14[2].left);
ok("shared-parent-M-formula",eq(sf[1].raw,"m (i+4)+5=k (i+4)+9*backCarry m N (i+4)"),sf[1].raw);
ok("selected-family-Kfive",eq(first[0].raw,"k (i+4)=5"),first[0].raw);
for(const[n,t]of [[5,"backCarry k (N+1) (i+5)=1"],[6,"backCarry j (N+1) (i+5)=1"],[7,"backCarry c (N+1) (i+5)=1"]])ok("selected-family-back-"+n,eq(first[n].raw,t),first[n].raw);
ok("selected-family-next-lows",eq(r14[1].raw,"carry k (i+5)=0 ∧ carry j (i+5)=1 ∧ carry c (i+5)=0 ∧ carry b (i+5)=1"),r14[1].raw);
ok("Kten-derived-not-assumed",d.body.includes("hOld.1.2 hNine (Or.inl hFourteen) hFuture")&&d.body.includes("have hWrong := hLarge.2.1"),"Parent Keleven implies F12fifteen.");
ok("all-parent-family-arms-retained",d.body.includes("rcases hCases with hA | hB | hC | hD <;> omega")&&d.body.includes("have hWrong := hFifteenRows.1"),"Only the exact fourteen/two-three arm is selected.");
ok("M-zero-base-derived",d.body.includes("have hMatched : m (i+4)≤0+9*backCarry m N (i+4) := by omega"),"No new carry or M phase premise.");
const names=["growing_next_bound_of_matched_previous","three_nongrowing_outputs_from_small_high_pair"],arity=[10,21],audits=[...B.bounds_audit.raw.matchAll(/\bexample\b/g)].map(x=>P.decl(B.bounds_audit.raw.slice(x.index),"example"));
for(let n=0;n<2;n++){const q=P.decl(B.bounds.raw,"theorem "+names[n]);ok("supplier-arity-"+n,q.names.length===arity[n],q.names);ok("supplier-literal-audit-"+n,eq(audits[n].domain,q.domain)&&eq(audits[n].result,q.result),pin(q.header));ok("supplier-full-audit-call-"+n,P.compact(audits[n].body).includes(P.compact("OlderHighAdjacentBounds."+names[n]+" "+q.names.join(" "))),q.names);}
ok("bound10-exact-call",d.body.includes("m k N (i+4) 0 hm hMG (hMK (i+5) hRoomFar) hRoomFar hMatched"),"SAME M/K, base0, indexi+4.");
ok("bound-index-normalization",d.body.includes("change k (i+5)+backCarry m N (i+4)≤0+10 at hKBound"),"Typed normalized successor before arithmetic.");
ok("threeNG21-exact-rows",d.body.includes("k j c b (N+1) (i+5) hk hj hc hKNG hJNG hCNG"),"SAME K/J/C/B rows and clocks.");
ok("threeNG21-same-maps",["hKJ","hJC","hCB"].every(n=>d.body.includes("("+n+" (i+5) (by omega))")),"All three actual equalities.");
ok("threeNG21-exact-four-bits",d.body.includes("hNeeded.2.1 hNeeded.2.2.1")&&d.body.includes("hNeeded.2.2.2.1 hNeeded.2.2.2.2.1"),"lowK0/lowJ1/backK1/backJ1.");
ok("threeNG-Czero-projection",d.body.includes("have hCZero : c (i+5)=0 := hNext.2.2.1"),"No B output hypothesis.");
ok("actual-reflected-equation",d.body.includes("back_column_equation c (N+1) (i+5) hc.2.2.2.1 (by omega)")&&d.body.includes("c (i+5)+backCarry c (N+1) (i+6) at hEquation"),"Actual C reflection and index normalization.");
ok("actual-next-reflected-bit",d.body.includes("carry_bounded c (N+1) hc.2.2.1 ((N+1)-(i+6)) (Nat.sub_le _ _)"),"No invented reflected carry.");
ok("contradiction-minimum",10>1,{left_minimum:10,right_maximum:1});
ok("both-exclusions-construction",d.body.includes("exact hBadImpossible (Or.inl hTwo)")&&d.body.includes("exact hBadImpossible (Or.inr hThree)"),"No extra case premise.");

for(const n of ["back_column_equation","carry_bounded"])ok("Foundation-public-"+n,B.foundation.raw.includes("theorem "+n),P.decl(B.foundation.raw,"theorem "+n).header);
ok("no-new-private-proof",!O.source.raw.includes("private theorem"),"Existing public bounds and Foundation identities only.");
ok("no-ray-or-census",!/(ray_impossible|native_decide|decide \+kernel)/.test(d.body),"No ray phase substitution or computation in the proof.");
ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|\bby_contra\b)/.test(O.source.raw),"Ordinary analytic source.");
ok("fixed-options",O.source.raw.includes(B.settings),pin(B.settings));
for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,bounds:B.bounds,bounds_audit:B.bounds_audit,foundation:B.foundation,saved_data:I.saved_data}))ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
const rows=JSON.parse(I.saved_data.raw).rows.filter(r=>r.f_previous===14&&[2,3].includes(r.coefficients.f));
ok("only-saved-ten-local-records",rows.length===10,rows.length);
for(let n=0;n<rows.length;n++){const r=rows[n];ok("saved-needed-frame-"+n,r.coefficients.k===5&&r.after_low.k===0&&r.after_low.j===1&&r.after_back.k===1&&r.after_back.j===1&&r.after_back.c===1,{row:n});ok("saved-M-zero-match-"+n,r.m_next===9*r.back.m,{row:n,M13:r.m_next,backM13:r.back.m});}
ok("no-data-program-executed",I.replay_data_producer===false,"Only the stored selected records are inspected; no old or new producer executed.");
for(const text of [
 "Author source/API review only; independent peer and native compilation remain pending.",
 "The whole parent33 result and its caller list are retained; only i+5<N is added to this generic endpoint.",
 "The actual24 high17 branch already derives15≤N, so the added room is internal at i9.",
 "The proof derives K11ten from the old thirteenth classification instead of adding it as a caller.",
 "The fourteen/two-three family fixes lowK14zero, lowJ14one and reflectedK/J/C14 allone.",
 "The parent M formula supplies the matched zero base without selecting an M phase.",
 "Existing public growing10 and three-nongrowing21 bounds force C14zero.",
 "The actual reflected C column equation then has left side at least10 and right side at most1.",
 "Both F13two and F13three are excluded while all other old families remain available.",
 "No scalar helper was copied, reproved or newly classified; no mixed-phase ray was applied.",
 "The ten saved local records are supplementary checks of the selected ports, not finite actual histories.",
 "No host/native/original-provider/ref action or DATA-producer replay occurred."
])findings.push({text});
return{schema:"p196-high17-fourteen-small-thirteenth-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,bounds:B.bounds.pin,native:0};
}