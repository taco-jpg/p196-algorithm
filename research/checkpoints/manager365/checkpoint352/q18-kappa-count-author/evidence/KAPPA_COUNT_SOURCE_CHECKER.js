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
ck("audit/parent-counts",eq(pfc.counts,[533,5594,311]),pfc);
ck("audit/full-terminal",fc.terminal===306,fc.terminal);
ck("audit/parent-contained",I.FULL.includes(I.PARENT_FULL));
const publicDecl=A.declarations.filter(d=>!d.header.startsWith("private "));
const publicBlocks=P.assertionBlocks(I.PUBLIC);
ck("audit/public-inventory",publicDecl.length===2&&publicBlocks.length===2);
for(let i=0;i<publicDecl.length;i++){
const d=publicDecl[i],ex=P.publicExample(d);
ck("audit/public-statement/"+d.name,norm(publicBlocks[i])===norm(ex));
ck("audit/full-statement/"+d.name,I.FULL.includes(ex));
ck("audit/public-axioms/"+d.name,I.PUBLIC.includes("#print axioms "+d.qualified));
ck("audit/full-axioms/"+d.name,I.FULL.includes("#print axioms "+d.qualified));
}
ck("source/import",I.SOURCE.startsWith("import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroAProfile\n"));
ck("source/own-count",A.declarations.length===13);
ck("source/used-count",A.used_contracts.length===155);
ck("source/complete-contracts",all.length===168);
ck("source/no-unverified-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(P.scanLean(I.SOURCE)));
const endpoint=req("seventeen_high_eighteen_kappa_zero_count_bound"),data=req("SeventeenHighEighteenKappaZeroCountData"),back=req("high_r_backward_modes"),obstruction=req("actual_kappa_zero_a_obstruction"),actualBound=req("supplied_kappa_zero_count_bound");
const parent=PA.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_a");
ck("source/original17",endpoint.arity===17&&eq(endpoint.args,parent.args));
ck("source/whole-parent-first",endpoint.type==="("+parent.type+") ∧\n    SeventeenHighEighteenKappaZeroCountData L W P a r u v q h p g b");
ck("source/parent-contract",eq(A.original17_parent,parent));
ck("source/parent-used",A.used_contracts.some(d=>eq(d,parent)));
ck("source/parent-proof-application",endpoint.body.includes("have retained := seventeen_high_eighteen_kappa_zero_a\n    L W P J a r u v q h p g b c e f old"));
ck("source/retention-pair",endpoint.body.includes("refine ⟨retained, ?_⟩"));
ck("source/same-original-supplier",endpoint.body.includes("have supplied := retained.2 k hk exited before i data"));
ck("source/same-count-walk",endpoint.body.includes("supplied.2 count positive bounded walk eighteen"));
ck("source/original-index-bound",endpoint.body.includes("have eight : 8 ≤ i + 2 * count := by omega"));
ck("source/four-terminal-zero",endpoint.body.includes("intro regularNine uOutZero vOutOne nextVFourteen kappaZero"));
ck("source/same-profile",endpoint.body.includes("have profile := profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero"));
ck("source/count-result",actualBound.type==="count ≤ 2"&&data.body.includes("EighteenKappaZeroAProfileAt L a (i + 2 * count) ∧ count ≤ 2"));
ck("source/zero-guard",data.body.includes("carry r (i + 2 * count + 1) = 0 →"));
ck("source/no-count1-collapse",!data.body.includes("count = 1"));
ck("count/three-domain-first",actualBound.body.indexOf("have three : 3 ≤ count")<actualBound.body.indexOf("walk (count - 2)")&&actualBound.body.indexOf("have three : 3 ≤ count")<actualBound.body.indexOf("walk (count - 3)"));
for(const token of ["walk (count - 2) (by omega)","walk (count - 3) (by omega)","rw [previousIndex, sameExit] at previous","rw [earlierIndex, sameExit] at earlier","incoming.1.1.2.2.1","incoming.2.1","previous.2.2.2.2.2.1","earlier.2.2.2.2.2.1"])ck("count/supply/"+token,actualBound.body.includes(token));
for(const token of ["last.1 previousHigh previousMiddleAt","previous.1 earlierHigh earlierMiddleAt","firstModes.1 (by omega) lowRTwo","secondModes.2.1 priorThree priorZero","secondModes.2.2 priorFive priorOne"])ck("count/frame/"+token,actualBound.body.includes(token));
ck("count/no-independent-row",S.independent_rows.length===0&&S.new_caller_inlets.length===0&&S.kappa1_premises.length===0);
ck("count/terminal-four",S.terminal.length===4);
ck("count/two-original-queries",S.actual_walk_queries.length===2);
for(const token of ["actual_ng_cell W r s","actual_ng_cell W r (s - 1)","actual_ng_cell W r (s - 2)","rw [olderNext] at previousUSum","rw [middleNext] at middleModes"])ck("backward/actual/"+token,back.body.includes(token));
for(const token of ["r (s - 1) = 8 ∧ r (s - 2) = 3","r (s - 1) = 9 ∧ r (s - 2) = 5","r s = 3 → carry r s = 0 → r (s - 1) = 8","r (s - 1) = 18 ∧ r (s - 2) = 5"])ck("backward/result/"+token,back.type.includes(token));
for(const token of ["actual_growing_cell L a (s - 3)","actual_growing_cell L a (s - 4)","actual_growing_cell L a (s - 5)","actual_growing_cell L a (s - 6)","actual_a_window L W a r (s - 5)","growing_low_outputs_equal","folded_carry_transition a L (s - 7)"])ck("obstruction/actual/"+token,obstruction.body.includes(token));
for(const token of ["have previousRRange : 8 ≤ r (s - 3) ∧ r (s - 3) ≤ 9","by_cases nine : a (s - 4) = 9","have previousAProfile","have farFloor","have compensated","have farProfile","have actualPriorBack := prior.2"])ck("obstruction/proof/"+token,obstruction.body.includes(token));
ck("obstruction/real-reflected-equation",obstruction.body.includes("rw [priorNext, priorReflected] at prior"));
ck("donors/count",A.copied_private.length===8);
for(const d of A.copied_private){ck("donor/literal/"+d.name,clean(req(d.name).declaration)===clean(d.declaration));ck("donor/owner/"+d.name,eq(H.ident(owners[d.owner.git_blob]),d.owner));}
const primitive=A.primitive_carry;ck("primitive/unchanged",owners[primitive.source.git_blob].slice(primitive.offset_utf16,primitive.end_utf16)===primitive.body);
ck("inverse/add-only",V.operation==="ADD_NEW_MODULE_PRESERVE_ALL_PARENTS"&&eq(V.preimage,H.ident(""))&&eq(V.postimage,H.ident(I.SOURCE))&&V.forward.offset_utf16===0&&V.forward.delete===""&&V.forward.text===I.SOURCE&&V.reverse.offset_utf16===0&&V.reverse.text===I.SOURCE&&V.reverse.replace_with==="");
ck("scope/open",G.P196==="OPEN"&&G.execution.lean===0&&G.execution.native===0&&G.execution.enumeration===0&&G.execution.new_admissions===0);
return{schema:"p196.manager365.kappa-zero-count.author-source-check.v1",source:H.ident(I.SOURCE),public:pc,full:fc,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,complete_contracts:actual,mathematical_topics:G.topics,status:"SOURCE_API_SCOPE_REVIEW_ONLY_UNCOMPILED",execution:{lean:0,native:0,host:0,provider:0,enumeration:0,new_admissions:0},P196:"OPEN"};
}
