function check(I,M){
const {H,P}=Function(I.ROOT_HELPER)(),A=JSON.parse(I.API),PA=JSON.parse(I.PARENT_API),S=JSON.parse(I.SUPPLY),V=JSON.parse(I.INVERSE),G=JSON.parse(I.ARGUMENT),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),norm=s=>P.scanLean(s).replace(/\s+/g," ").trim(),clean=s=>s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
const owners={};for(const r of M.inputs){ck("identity/"+r.role,eq(H.ident(I[r.role]),r.identity));owners[r.identity.git_blob]=I[r.role];}
const all=[...A.declarations,...A.used_contracts],actual=[];for(const d of all){const source=owners[d.owner];if(typeof source!=="string")throw Error("MISSING_OWNER:"+d.owner);const got=P.apiDecl(source,d.name,d.owner);got.body=clean(got.body);got.declaration=clean(got.declaration);actual.push(got);for(const field of Object.keys(got))ck("contract/"+d.qualified+"/"+field,eq(got[field],d[field]));}
const req=n=>{const d=A.declarations.find(d=>d.name===n);if(!d)throw Error("MISSING_OWN:"+n);return d;};
const count=s=>{const blocks=P.assertionBlocks(s);let args=0,bodies=0,terminal=0;for(const b of blocks){const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;const split=(()=>{let depth=0;for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))depth++;else if(")]}".includes(t[j]))depth--;else if(depth===0&&t[j]===":"&&t[j+1]==="=")return j;}throw Error("NO_TOP_LEVEL_ASSERTION_ASSIGNMENT");})();const p=t.slice(split+2);if(/\brfl\b/.test(p)||/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(p))bodies++;if(/^\s*by\s+(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(p))terminal++;}return{counts:[blocks.length,args,bodies],terminal};};
const pc=count(I.PUBLIC),fc=count(I.FULL),pfc=count(I.PARENT_FULL);
ck("audit/public-counts",eq(pc.counts,A.counts.public_expected),pc);
ck("audit/full-counts",eq(fc.counts,A.counts.full_expected),fc);
ck("audit/parent-counts",eq(pfc.counts,[535,5623,312]),pfc);
ck("audit/full-terminal",fc.terminal===309,fc.terminal);
ck("audit/parent-contained",I.FULL.includes(I.PARENT_FULL));
const publicDecl=A.declarations.filter(d=>!d.header.startsWith("private "));
const publicBlocks=P.assertionBlocks(I.PUBLIC);
ck("audit/public-inventory",publicDecl.length===4&&publicBlocks.length===4);
for(let i=0;i<publicDecl.length;i++){
const d=publicDecl[i],ex=P.publicExample(d);
ck("audit/public-statement/"+d.name,norm(publicBlocks[i])===norm(ex));
ck("audit/full-statement/"+d.name,I.FULL.includes(ex));
ck("audit/public-axioms/"+d.name,I.PUBLIC.includes("#print axioms "+d.qualified));
ck("audit/full-axioms/"+d.name,I.FULL.includes("#print axioms "+d.qualified));
}

ck("source/import",I.SOURCE.startsWith("import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountBound\n"));
ck("source/own-count",A.declarations.length===19);
ck("source/used-count",A.used_contracts.length===159);
ck("source/complete-contracts",all.length===178);
ck("source/no-unverified-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|by_contra)\b/.test(P.scanLean(I.SOURCE)));
const endpoint=req("seventeen_high_eighteen_kappa_zero_count_two"),data=req("SeventeenHighEighteenKappaZeroCountTwoData"),entry=req("KappaZeroCountTwoEntryAt"),ap=req("KappaZeroCountTwoAAt"),sup=req("supplied_count_two_entry"),idx=req("original_high_index_seven"),near=req("actual_before_three_or_five"),far=req("actual_before_eight_modes"),a=req("actual_count_two_a");
const parent=PA.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_bound");
ck("source/original17",endpoint.arity===17&&eq(endpoint.args,parent.args));
ck("source/whole-parent-first",endpoint.type==="("+parent.type+") ∧\n    SeventeenHighEighteenKappaZeroCountTwoData L W P a r u v q h p g b");
ck("source/parent-contract",eq(A.original17_parent,parent));
ck("source/parent-used",A.used_contracts.some(d=>eq(d,parent)));
for(const token of ["have retained := seventeen_high_eighteen_kappa_zero_count_bound\n    L W P J a r u v q h p g b c e f old","refine ⟨retained, ?_⟩","retained.2 k hk exited before i highExit","supplied.2 count positive bounded walk eighteen","intro regularNine uOutZero vOutOne nextVFourteen kappaZero","profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero","refine ⟨known.1, known.2, ?_⟩","intro countTwo","i k count (i + 2 * count) old hk before highExit walk countTwo rfl"])ck("endpoint/"+token,endpoint.body.includes(token));
ck("data/conditional-count-two",data.body.includes("EighteenKappaZeroAProfileAt L a (i + 2 * count) ∧ count ≤ 2 ∧\n          (count = 2 → 7 ≤ i ∧"));
ck("data/retain-count-one",!data.body.includes("count = 1")&&!data.body.includes("False"));
ck("supply/no-new-inlets",S.new_caller_inlets.length===0&&S.independent_rows.length===0&&S.new_count_or_clock.length===0);
ck("supply/original17",S.original_input_count===17);
ck("supply/four-terminal",S.terminal.length===4);
ck("supply/same-source",eq(S.source,H.ident(I.SOURCE)));
ck("walk/only-previous",sup.body.includes("walk (count - 2) (by omega)")&&!sup.body.includes("walk (count - 3)"));
ck("walk/count-two-input",sup.header.includes("(countTwo : count = 2)"));
ck("before/internal-index",sup.body.indexOf("have iSeven := original_high_index_seven")<sup.body.indexOf("before (i - 4) (by omega)"));
for(const token of ["have eight : 8 ≤ s := by omega","have four : 4 ≤ i := by omega","have lastA := incoming.1.1.2.2.1","have room := lastA.2.1","have previousIndex : i + 2 * (count - 2) = s - 4 := by omega","rw [previousIndex, sameExit] at previous","before (i - 4) (by omega)","have beforeIndex : 3 + (i - 4) = s - 5 := by omega","rw [beforeIndex] at beforeMiddle"])ck("supply/room/"+token,sup.body.includes(token));
for(const token of ["old.1.1.1","have fixed := old.1.1","have qSix : q 6 = 8 ∨ q 6 = 17","by_cases atFour : i = 4","rw [atFour] at qTen","by_cases atFive : i = 5","rw [atFive] at uOrdinary","by_cases atSix : i = 6","rw [atSix] at qTen"])ck("index/"+token,idx.body.includes(token));
ck("index/result",idx.type==="7 ≤ i");
ck("assembly/r3-same-a",sup.body.includes("actual_kappa_zero_a_obstruction L W a r s\n        width aa endA mapA eight room profile (Or.inl ⟨rEight, rThree, farEight⟩)"));
ck("assembly/same-a-profile",sup.body.includes("actual_count_two_a L W a r s\n    width aa endA mapA eight room profile kept.2 kept.1 middle.1"));
ck("assembly/same-before",sup.body.includes("sameSystem eight room previous.1 beforeMiddle rModes"));
ck("assembly/retain-r4-until-floor",sup.body.includes("have lowerR := aPorts.2.1")&&sup.body.includes("rcases rAlternatives with fourMode | nineMode")&&sup.body.includes("rcases fourMode with ⟨rFour, _, _⟩"));
ck("assembly/actual-r9-precursor",sup.body.includes("have farA := aPorts.2.2 far.2.1"));

for(const token of ["actual_ng_cell W r (s - 4)","actual_ng_cell W r (s - 5)","actual_ng_cell W u (s - 5)","actual_ng_cell W v (s - 5)","actual_growing_cell W q (s - 4)","actual_growing_cell W q (s - 5)","folded_carry_transition q W (s - 5)","folded_carry_transition q W (s - 6)","actual_ng_cell P h (s - 4)","actual_ng_cell P p (s - 4)","actual_ng_cell P h (s - 5)","actual_ng_cell P p (s - 5)"])ck("near/actual/"+token,near.body.includes(token));
for(const token of ["have previousQChoices : q (s - 5) = 8 ∨ q (s - 5) = 17","have previousQEight : q (s - 5) = 8","have previousG : g (s - 5) = 9 := priorNine.1.1.1","have previousHLower : 8 ≤ h (s - 5)","have previousHNine : h (s - 5) = 9","have previousPNine : p (s - 5) = 9","exact ⟨previousHNine, previousPNine, priorNine.1.1"])ck("near/proof/"+token,near.body.includes(token));
ck("near/alternative-order",near.body.indexOf("have previousQChoices")<near.body.indexOf("have previousQEight"));
for(const token of ["r (s - 4) = 3 → r (s - 5) = 8","r (s - 5) = 18 ∧ carry r (s - 5) = 0","u (s - 5) = 16 ∧ v (s - 5) = 14","carry u (s - 5) = 1 ∧ carry v (s - 5) = 0"])ck("near/conclusion/"+token,near.type.includes(token));
for(const token of ["actual_growing_cell L a (s - 3)","actual_growing_cell L a (s - 4)","actual_growing_cell L a (s - 5)","actual_growing_cell L a (s - 6)","folded_carry_transition a L (s - 7)","by_cases nine : a (s - 4) = 9","quotient_pair_off_nine","have actualPriorBack := prior.2","rcases prior with ⟨actualPriorLow, actualPriorBack⟩","rw [priorNext, priorReflected, aEarlierBackZero] at prior"])ck("a/actual/"+token,a.body.includes(token));
for(const token of ["t = 3 ∧ a (s - 4) = 15 ∧ a (s - 5) = 9 ∧ a (s - 6) = 8","have lowerR : 8 ≤ r (s - 6)","have farProfile : r (s - 6) = 9 →","carry a (L - (s - 7)) = carry a (s - 6)"])ck("a/result/"+token,a.body.includes(token));
for(const token of ["a (s - 3) = 3 + 9 * carry a (s - 2)","a (s - 2) + 3 = 8 + 9 * carry a (s - 1)","a (s - 1) = 3 + 9 * carry a s","a s + 3 = 4 + 9 * carry a (s + 1)","a (s + 1) = 7 + 9 * carry a (s + 2)"])ck("a/profile/"+token,ap.body.includes(token));
for(const token of ["actual_growing_cell W q (s - 5)","folded_carry_transition q W (s - 5)","folded_carry_transition q W (s - 6)","actual_ng_cell W r (s - 6)","actual_ng_cell W u (s - 6)","actual_ng_cell W v (s - 6)","have olderQModes : q (s - 6) = 1 ∨ q (s - 6) = 10"])ck("far/actual/"+token,far.body.includes(token));
for(const token of ["r (s - 6) = 4 ∧ carry r (s - 6) = 0","r (s - 6) = 9 ∧ carry r (s - 6) = 0","q (s - 6) = 10 ∧ r (s - 6) = 5","carry u (s - 6) = 1 ∧ carry v (s - 6) = 0","carry u (W - (s - 6)) = 1 ∧ carry v (W - (s - 6)) = 0"])ck("far/all-alternatives/"+token,far.type.includes(token));
for(const token of ["KappaZeroCountTwoAAt L a s","FlatNineAt P h p g (s - 5) ∧ q (s - 5) = 8","q (s - 6) = 1 ∧ r (s - 6) = 9","carry r (s - 6) = 0 ∧ carry r (W - (s - 6)) = 1","u (s - 6) = 9 ∧ v (s - 6) = 0","a (s - 7) = 1 + 9 * carry a (s - 6)","carry a (L - (s - 7)) = carry a (s - 6)"])ck("entry/"+token,entry.body.includes(token));
ck("donors/count",A.copied_private.length===10);
for(const d of A.copied_private){ck("donor/literal/"+d.name,clean(req(d.name).declaration)===clean(d.declaration));ck("donor/owner/"+d.name,eq(H.ident(owners[d.owner.git_blob]),d.owner));const original=P.apiDecl(owners[d.owner.git_blob],d.name,d.owner.git_blob);ck("donor/original/"+d.name,clean(original.declaration)===clean(d.declaration));}
const primitive=A.primitive_carry;ck("primitive/unchanged",owners[primitive.source.git_blob].slice(primitive.offset_utf16,primitive.end_utf16)===primitive.body);
ck("inverse/add-only",V.operation==="ADD_NEW_MODULE_PRESERVE_ALL_PARENTS"&&eq(V.preimage,H.ident(""))&&eq(V.postimage,H.ident(I.SOURCE))&&V.forward.offset_utf16===0&&V.forward.delete===""&&V.forward.text===I.SOURCE&&V.reverse.offset_utf16===0&&V.reverse.text===I.SOURCE&&V.reverse.replace_with==="");
ck("scope/open",G.P196==="OPEN"&&G.execution.lean===0&&G.execution.native===0&&G.execution.enumeration===0&&G.execution.new_admissions===0);
ck("scope/topic-count",G.topics.length===22);
return{schema:"p196.manager365.kappa-zero-count-two.author-source-check.v1",source:H.ident(I.SOURCE),public:pc,full:fc,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,complete_contracts:actual,mathematical_topics:G.topics,status:"SOURCE_API_SCOPE_REVIEW_ONLY_UNCOMPILED",execution:{lean:0,native:0,host:0,provider:0,enumeration:0,new_admissions:0},P196:"OPEN"};
}
return check;
