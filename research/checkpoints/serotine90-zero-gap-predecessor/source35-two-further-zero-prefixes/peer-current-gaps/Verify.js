function verifyTwoFurtherZeroPeer(P) {
"use strict";
const I=JSON.parse(P.author_input.raw),IDX=JSON.parse(P.index.raw);
const U=Function(I.byte_utility.source+";return P196RawDataBytes;")();
const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
const checks=[];function ck(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
function record(name,s,r){const z=identity(s);ck(name,z.computed_git_blob===(r.git_blob||r.computed_git_blob)&&z.bytes===r.bytes&&z.sha256===r.sha256);}
const M="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35TwoFurtherZeroPrefixes",N="actual196_source35_two_further_zero_prefixes";
const PM="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FollowingZeroPrefix",PN="actual196_source35_following_zero_prefix";
const GM="P196.Actual196NongrowthAdjacency.ZeroGapNongrowingZeroIntervalTransport";
const F=I.files,S=F.source.content,A=F.audit.content,OLD=I.parent_files.actual.content;
const API=JSON.parse(F.api.content),T=JSON.parse(F.types.content),C=JSON.parse(F.closure.content),J=JSON.parse(F.inverse.content),PC=JSON.parse(I.parent_files.closure.content);
const imports=s=>Array.from(s.matchAll(/^import ([^\r\n]+)$/gm),x=>x[1]);
function header(s,n){const b=s.indexOf("theorem "+n+"\n"),e=s.indexOf(" := by",b);if(b<0||e<0)throw Error("header");return s.slice(b,e);}
function binders(h){let depth=0,start=-1,end=-1;const groups=[];for(let i=h.indexOf("\n")+1;i<h.length;i++){if(h[i]==="("){if(depth===0)start=i;depth++;}else if(h[i]===")"){depth--;if(depth===0)groups.push(h.slice(start,i+1));}else if(h[i]===":"&&depth===0){end=i;break;}}if(end<0)throw Error("caller");return{prefix:h.slice(h.indexOf("\n"),end+1),groups,names:groups.flatMap(g=>g.slice(1,g.indexOf(":")).trim().split(/\s+/))};}
function tuple(s){const a=Array.from(s.matchAll(/^  exact ⟨([^\r\n]*)⟩$/gm));if(a.length!==1)throw Error("outer tuple");return a[0][1].split(",").map(x=>x.trim());}
record("complete author input",P.author_input.raw,P.author_input);
record("complete author index",P.index.raw,P.index);
record("complete author verifier",P.author_verifier.raw,P.author_verifier);
record("complete author results",P.author_results.raw,P.author_results);
ck("hard input/index anchors",P.author_input.git_blob==="03f213cb3f538f993087e95d47c9b26440ea82eb"&&P.index.git_blob==="64ad914adac8e12f122fd5eb0c223aad36df9f68");
ck("hard selected source/audit anchors",F.source.git_blob==="639d97fb46fb7359d7810f0d76f0133c521c16e0"&&F.audit.git_blob==="7a51f2fa53bdacf62c955aa160bded4df13f71ec");
ck("hard selected API/type/inverse anchors",F.api.git_blob==="7256486d823012046acfa1f45f94d6a1882c1293"&&F.types.git_blob==="5e332c011630599e85e02668e2b87309c4d0804a"&&F.inverse.git_blob==="9ae90b0835ca51d21a3d25d11ebe866ba1313c9f");
for(const [k,f]of Object.entries(F))record("whole selected file "+k,f.content,f);
for(const [k,f]of Object.entries(I.parent_files))record("whole retained parent file "+k,f.content,f);
ck("author231 reproduced once exactly",P.author_reproduction.status==="EXACT"&&P.author_reproduction.execution_count===1&&P.author_reproduction.checks===231&&P.author_reproduction.result_raw===P.author_results.raw);
ck("author231 complete pass",JSON.parse(P.author_results.raw).checks_passed===231&&JSON.parse(P.author_results.raw).checks.every(x=>x.pass));
ck("author reproduction source-only",P.author_reproduction.native_execution===false&&P.author_reproduction.python_execution===false);
ck("completed parent278 review bound",I.parent_independent_source_review_index==="843c8d968eb85a5ab7b226eeb7a59337d25d12c9"&&IDX.parent.independent_source_peer===I.parent_independent_source_review_index);
ck("unchanged parent sources",I.parent_files.actual.git_blob==="e5de27624368c473481a2e5418f554f9a138598d"&&I.parent_files.generic.git_blob==="d5d4cc1663377a22aee4c07ff1a657e694c089bc");
ck("new source excluded from fixed22",P.fixed22_modules.length===22&&!P.fixed22_modules.includes(M));
const seen=new Set(),graph={};
for(const r of C.sources){const s=I.sources[r.module];if(typeof s!=="string")throw Error("missing dependency");record("full DAG identity "+r.module,s,r);const deps=imports(s).filter(x=>x.startsWith("P196."));ck("full DAG import order "+r.module,eq(deps,r.imports)&&deps.every(x=>seen.has(x))&&!seen.has(r.module));seen.add(r.module);graph[r.module]=deps;}
const reach=new Set();function visit(m){if(reach.has(m))return;if(!graph[m])throw Error("unclosed DAG");reach.add(m);graph[m].forEach(visit);}visit(M);
ck("exact27-node closure",seen.size===27&&reach.size===27&&C.count===27&&Object.keys(I.sources).length===27);
ck("all26 parent records literal",PC.sources.length===26&&eq(C.sources.slice(0,26),PC.sources));
ck("only one appended source",C.sources[26].module===M&&I.sources[M]===S&&I.sources[PM]===OLD&&I.sources[GM]===I.parent_files.generic.content);
ck("two direct imports exact",eq(imports(S),[PM,GM]));
ck("only Std external",eq([...new Set(Object.values(I.sources).flatMap(imports).filter(x=>!x.startsWith("P196.")))],["Std"]));
ck("effective corrected ancestors literal",["679145c7099c9b240474804fc64104377522ada9","d4eae666d9f8719a5a9077cfe6d4769f6e12f769","c76a1c50ce7429a4db18aac48aa4a74e439d9063"].every(x=>C.sources.some(r=>r.computed_git_blob===x)));
const H=header(S,N),OH=header(OLD,PN),B=binders(H),OB=binders(OH);
ck("full source/API/type literal",H===I.public_header&&H===API.full_public_header&&H===T.full_public_header);
ck("one full13 endpoint",API.full_endpoints===1&&API.explicit_arguments===13&&T.full_endpoint_count===1&&T.full_explicit_arguments===13);
ck("exact13 caller names",eq(B.names,["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"])&&eq(B.names,API.argument_names));
ck("complete typed caller prefix unchanged",B.prefix===OB.prefix&&eq(B.groups,OB.groups));
ck("no room/i caller introduced",!B.names.includes("hRoom")&&!B.names.includes("hiRoom")&&!B.names.includes("i"));
ck("one ordinary theorem namespace",(S.match(/^theorem /gm)||[]).length===1&&S.includes("\nnamespace "+M+"\n")&&S.endsWith("\nend "+M+"\n"));
ck("ordinary fixed source options",eq(S.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]));
ck("no unsupported proof bypass",!/\b(sorry|admit|native_decide|run_tac|implemented_by|norm_num|by_contra)\b/.test(S));
ck("no new definitions or axioms",!/^(private )?(def|axiom|opaque|unsafe|partial|instance|abbrev)\b/m.test(S));
ck("no new arbitrary canonical choice",!/(canonical_exists|canonical_predecessor|Classical\.choose|Nonempty\.some)/.test(S));
ck("no row enumeration tactic",!/\b(interval_cases|fin_cases|decide)\b/.test(S));
ck("full imported example literal",count(A,H.replace("theorem "+N,"example")+" := by")===1);
ck("full direct imported application",A.includes("exact "+M+"."+N+"\n    "+B.names.join(" "))&&count(A,"\nexample\n")===1);
ck("audit selected import and all namespaces",eq(imports(A),[M])&&eq(A.match(/^open .+$/gm),S.match(/^open .+$/gm)));
ck("source/audit full axiom requests",count(S,"#print axioms "+N)===1&&count(A,"#print axioms "+M+"."+N)===1);
ck("exact API source/audit records",API.source.git_blob===F.source.git_blob&&API.source.bytes===F.source.bytes&&API.full_audit.git_blob===F.audit.git_blob&&API.full_audit.bytes===F.audit.bytes);
ck("support definitions empty",eq(API.support_definitions,[])&&eq(T.support_definitions,[]));
ck("old full parent header literal",OH===I.parent_header&&OH===API.parent.full_public_header&&OH===T.complete_parent_header);
ck("entire old result plus82nd component",H===OH.replace(PN,N)+"\n        ∧ "+I.extended_following);
ck("same following type literal",T.selected_parent_following===I.parent_following&&T.extended_following===I.extended_following&&OLD.includes("have hFollowingZeros : "+I.parent_following+" := by"));
ck("old fourteen inner facts retained",I.extended_following.startsWith(I.parent_following.replace("(∃ (x y : Nat → Nat),","(∃ (x y z u : Nat → Nat),").slice(0,-1)+" ∧\n"));
const before=tuple(OLD),after=tuple(S);
ck("old81 preserved in82 constructor",before.length===81&&after.length===82&&eq(after.slice(0,81),before)&&after[81]==="hFurtherZeros");
ck("parent constructor terms exact",eq(before,I.parent_terms));
const obtained=S.match(/  obtain ⟨([^]*?)⟩ :=\n    P196\./);
ck("all81 original components obtained",obtained&&eq(obtained[1].split(",").map(x=>x.trim()),before));
ck("one unchanged full13 parent call",count(S,PM+"."+PN+"\n      k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3")===1);
ck("original81st x/y copied then destructured",S.includes("have hFollowingCopy := hFollowingZeros\n  obtain ⟨x, y, hx, hxAdm, hy, hyAdm, hrx, hXOne, hxNG, hXWidth,\n    hxy, hXZeros, hX14, hY18, hXThree, hYZeros⟩ := hFollowingCopy"));
ck("complete new existential in proof",S.includes("have hFurtherZeros : "+I.extended_following+" := by"));
const m=S.slice(S.indexOf("  have hFurtherZeros :")).match(/\n    exact ⟨([^]*?)⟩/),inner=m[1].split(",").map(x=>x.trim());
ck("exact32 inner terms",inner.length===32&&eq(inner,I.inner_terms)&&eq(inner,API.new_following.full_constructor_terms));
ck("SAME x/y plus physical z/u",eq(inner.slice(0,4),["x","y","z","u"]));
ck("fourteen old proof terms unchanged",eq(inner.slice(4,18),["hx","hxAdm","hy","hyAdm","hrx","hXOne","hxNG","hXWidth","hxy","hXZeros","hX14","hY18","hXThree","hYZeros"]));
ck("fourteen new proof terms exact",eq(inner.slice(18),["hYHead","hyNG","hYWidth","hz","hzAdm","hyz","hZHead","hzNG","hZWidth","hZZeros","hu","huAdm","hzu","hUZeros"]));
ck("81/82 and16/32 metadata exact",API.actual_components===82&&API.retained_parent_components===81&&API.new_following.retained_x_y_terms===16&&API.new_following.full_constructor_count===32&&API.additional_facts.length===14);
ck("exact actual times and widths",eq(API.canonical_times,{d:"k",r:"k+1",x:"k+2",y:"k+3",z:"k+4",u:"k+5"})&&eq(API.widths,{x:"W+1",y:"W+1",z:"W+1",u:"W+1"}));
ck("no claim of u nongrowth",!S.includes("carry (columnSum u"));

const Foundation=I.sources["P196.Foundations.LychrelDigitSums"];
ck("accepted Foundation exact8a865",identity(Foundation).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
for(const n of ["carry_bounded","next_column_no_overflow","outer_small_no_overflow","canonical_next_no_overflow","canonical_admissible"])ck("public physical Foundation supplier "+n,new RegExp("^theorem "+n+"\\b","m").test(Foundation));
ck("exact NG identity includes nonnegative correction",Foundation.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)"));
ck("exact small head bound8",Foundation.includes("(ha : Admissible L q) (hsmall : q 0 ≤ 8) : carry q L=0"));
ck("canonical supplier uses actual output",Foundation.includes("Canonical (Lychrel196.step n) (output (columnSum d L)) L"));
ck("exact prior generic11 transport",identity(I.sources[GM]).computed_git_blob==="d5d4cc1663377a22aee4c07ff1a657e694c089bc");
ck("physical suppliers each reused twice",["next_column_no_overflow ","carry_bounded ","canonical_next_no_overflow ","NormalizationBridge.canonical_admissible ","nongrowing_zero_interval_of_small_boundaries\n"].every(x=>count(S,x)===2));
ck("two small-head clock calls",count(S,"NormalizationBridge.outer_small_no_overflow\n")===2);
ck("no duplicate generic transport proof",!S.includes("folded_carry_transition")&&!S.includes("folded_emission_no_overflow"));
const spans=[
["actual x reflected carry bound","carry_bounded (columnSum x (W+1)) (W+1) hxAdm.2.2.1 (W+1-1) (by omega)"],
["actual x lowzero","have hXLowZero : carry (columnSum x (W+1)) 0 = 0 := rfl"],
["y outer exact physical equality","next_column_no_overflow (columnSum x (W+1)) (W+1) 0\n    hxAdm.1 hxAdm.2.2.2.1 hxNG"],
["y SAME join and head1","rw [hxy 0 (by omega), hXOne, hXLowZero] at hYOuter"],
["y complete index normalization","simp only [Nat.zero_add, Nat.sub_zero, hxNG] at hYOuter"],
["y head3 derived","have hYHead : columnSum y (W+1) 0 ≤ 3 := by omega"],
["actual y NG","NormalizationBridge.outer_small_no_overflow\n      (columnSum y (W+1)) (W+1) hyAdm (by omega)"],
["deterministic z output","let z : Nat → Nat := output (columnSum y (W+1))"],
["accepted z canonical transport","have hz := canonical_next_no_overflow (orbit 196 (k+3)) y (W+1) hy hyNG"],
["z definitional time","have hTimeZ : step (orbit 196 (k+3)) = orbit 196 (k+4) := rfl\n  rw [hTimeZ] at hz"],
["z SAME chosen output","change Canonical (orbit 196 (k+4)) z (W+1) at hz"],
["full y-z join","have hyz : ∀ s, s < W+1 →\n      nextColumns (columnSum y (W+1)) (W+1) s =\n        columnSum z (W+1) s := by\n    intro s _hs\n    simp only [nextColumns, hyNG, ite_true, z]"],
["actual y reflected carry bound","carry_bounded (columnSum y (W+1)) (W+1) hyAdm.2.2.1 (W+1-1) (by omega)"],
["z normalized SAME head equality","rw [hyz 0 (by omega), hYLowZero] at hZOuter\n  simp only [Nat.zero_add, Nat.sub_zero, hyNG] at hZOuter"],
["z head7 derived","have hZHead : columnSum z (W+1) 0 ≤ 7 := by omega"],
["actual z NG","NormalizationBridge.outer_small_no_overflow\n      (columnSum z (W+1)) (W+1) hzAdm (by omega)"],
["deterministic u output","let u : Nat → Nat := output (columnSum z (W+1))"],
["accepted u canonical transport","have hu := canonical_next_no_overflow (orbit 196 (k+4)) z (W+1) hz hzNG"],
["u definitional time","have hTimeU : step (orbit 196 (k+4)) = orbit 196 (k+5) := rfl\n  rw [hTimeU] at hu"],
["u SAME chosen output","change Canonical (orbit 196 (k+5)) u (W+1) at hu"],
["full z-u join","have hzu : ∀ s, s < W+1 →\n      nextColumns (columnSum z (W+1)) (W+1) s =\n        columnSum u (W+1) s := by\n    intro s _hs\n    simp only [nextColumns, hzNG, ite_true, u]"],
["z left zero boundary","have hYLeft := hYZeros 4 (by omega) (by omega)"],
["z right zero boundary","have hYRight := hYZeros (i-1) (by omega) (by omega)"],
["z left index closed","have hYBefore : columnSum y (W+1) (5-1) ≤ 8 := by\n      change columnSum y (W+1) 4 ≤ 8\n      omega"],
["z old inner zero transport","exact hYZeros j (by omega) (by omega)"],
["first complete generic11 call","nongrowing_zero_interval_of_small_boundaries\n      (columnSum y (W+1)) (W+1) 5 (i-1) hyAdm hyNG (by omega) (by omega)\n      hYBefore (by omega) hYInner"],
["z SAME output transport","have hZero := hZeroOutputs j hj5 hji\n    rw [hyz j (by omega)] at hZero\n    exact hZero"],
["u exact nonempty split","by_cases hRoom : 6 < i-2"],
["u left boundary guarded","· have hZLeft := hZZeros 5 (by omega) (by omega)"],
["u right boundary guarded","have hZRight := hZZeros (i-2) (by omega) (by omega)"],
["u left index closed","have hZBefore : columnSum z (W+1) (6-1) ≤ 8 := by\n        change columnSum z (W+1) 5 ≤ 8\n        omega"],
["u old inner zero transport","exact hZZeros j (by omega) (by omega)"],
["second complete generic11 call","nongrowing_zero_interval_of_small_boundaries\n        (columnSum z (W+1)) (W+1) 6 (i-2) hzAdm hzNG (by omega) (by omega)\n        hZBefore (by omega) hZInner"],
["u SAME output transport","have hZero := hZeroOutputs j hj6 hji\n      rw [hzu j (by omega)] at hZero\n      exact hZero"],
["empty u interval no boundary demand","    · intro j hj6 hji\n      omega\n  have hFurtherZeros"]
];
for(const [name,span]of spans)ck("proof "+name,S.includes(span));
ck("two width equalities derived by exact clocks",S.includes("simp [nextWidth, hyNG]")&&S.includes("simp [nextWidth, hzNG]"));
ck("both new admissible rows reuse canonicality",S.includes("NormalizationBridge.canonical_admissible (orbit 196 (k+4)) z (W+1) hz")&&S.includes("NormalizationBridge.canonical_admissible (orbit 196 (k+5)) u (W+1) hu"));
ck("numeric head threshold comparisons",2*1+1===3&&2*3+1===7&&3<=8&&7<=8);
ck("manual interval obligations retained",P.manual_review.z_boundary==="i>=5 suffices, including empty z intervals"&&P.manual_review.u_boundary==="6<i-2 iff the requested u interval is nonempty");
ck("unconditional exact z/u intervals",I.extended_following.includes("(∀ j, 5 ≤ j → j < i-1 → columnSum z (W+1) j = 0)")&&I.extended_following.endsWith("(∀ j, 6 ≤ j → j < i-2 → columnSum u (W+1) j = 0))"));

ck("six complete selected creations",J.creations.length===6&&J.complete_file_creations===6);
for(const q of J.creations){
ck("full creation forward/reverse "+q.key,q.before===""&&q.after===F[q.key].content&&q.forward.remove===q.before&&q.forward.insert===q.after&&q.inverse.remove===q.after&&q.inverse.insert===q.before);
record("creation exact result "+q.key,q.after,q.after_identity);
}
let stages=0;
for(const c of J.components){let last=null;for(const q of c.stages){
ck("full component inverse "+q.label,(last===null||last===q.before)&&q.forward.remove===q.before&&q.forward.insert===q.after&&q.inverse.remove===q.after&&q.inverse.insert===q.before);
record("component before identity "+q.label,q.before,q.before_identity);
record("component after identity "+q.label,q.after,q.after_identity);
last=q.after;stages++;
}}
ck("five exact header/type/constructor stages",stages===5&&J.component_stages===5);
const prep=J.source_preparation;
ck("unpublished draft provenance retained",J.source_preparation_pairs===1&&prep.published_before===false&&prep.after===S);
ck("complete preparation forward/reverse",prep.forward.remove===prep.before&&prep.forward.insert===prep.after&&prep.inverse.remove===prep.after&&prep.inverse.insert===prep.before);
record("whole unpublished draft identity",prep.before,prep.before_identity);
record("whole selected preparation identity",prep.after,prep.after_identity);
let state=prep.before;
for(const [i,q]of prep.exact_hunks.entries()){ck("source preparation literal span "+i,count(state,q.find)===1&&q.occurrences===1);state=state.replace(q.find,q.replace);}
ck("four exact preparation spans",state===S&&prep.exact_hunks.length===4&&J.source_preparation_hunks===4);
for(const [i,q]of prep.exact_hunks.slice().reverse().entries()){ck("inverse preparation literal span "+i,count(state,q.replace)===1);state=state.replace(q.replace,q.find);}
ck("complete preparation restores original",state===prep.before);
ck("preparation leaves public type unchanged",header(prep.before,N)===H&&prep.public_type_unchanged===true);
ck("new authority remains source-only",API.status==="SOURCE_ONLY_NATIVE_PENDING"&&T.status===API.status&&C.status===API.status&&J.status===API.status&&API.native===null&&API.accepted_objects===null&&API.workflow===null&&API.base===null&&T.runtime===null&&C.runtime===null&&J.native===null);
ck("parent metadata pending resolved only in final index",API.parent.independent_peer===null&&IDX.parent.independent_source_peer==="843c8d968eb85a5ab7b226eeb7a59337d25d12c9");
ck("draft author-checker parsing correction disclosed",I.author_checker_prepublication_correction!==undefined);
ck("review operations remain source only",P.operations.source_review===true&&Object.entries(P.operations).filter(([k])=>k!=="source_review").every(([,v])=>v===false));
return{
 schema:"P196.Root179.TwoFurtherZeroPrefixes.IndependentChecks.v1",status:"PASS_SOURCE_ONLY",checks:checks.length,failed_checks:0,
 scope:{new_modules:1,full_endpoints:1,explicit_arguments:13,source_closure:27,retained_parent_nodes:26,old_outer_components:81,new_outer_components:82,inner_terms:32,old_inner_facts:14,new_inner_facts:14,complete_file_creations:6,component_stages:5,unpublished_preparation_pairs:1,preparation_hunks:4},
 corrections:[],author_reproduction:{checks:231,exact:true,execution_count_in_review:1},
 qualification:"Complete manual source/API review with independently executable byte, interface, import-DAG and inverse checks. No Lean elaboration, proof replay, new census, archive/controller/provider execution or ref action.",
 results:checks
};
}
