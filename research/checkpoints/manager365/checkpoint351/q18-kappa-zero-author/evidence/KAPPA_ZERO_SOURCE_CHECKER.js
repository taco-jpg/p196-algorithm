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
ck("audit/parent-counts",eq(pfc.counts,[530,5562,309]),pfc);
ck("audit/full-terminal",fc.terminal===305,fc.terminal);
ck("audit/parent-contained",I.FULL.includes(I.PARENT_FULL));
const publicDecl=A.declarations.filter(d=>!d.header.startsWith("private "));
const publicBlocks=P.assertionBlocks(I.PUBLIC);
ck("audit/public-inventory",publicDecl.length===3&&publicBlocks.length===3);
for(let i=0;i<publicDecl.length;i++){
const d=publicDecl[i],ex=P.publicExample(d);
ck("audit/public-statement/"+d.name,norm(publicBlocks[i])===norm(ex));
ck("audit/full-statement/"+d.name,I.FULL.includes(ex));
ck("audit/public-axioms/"+d.name,I.PUBLIC.includes("#print axioms "+d.qualified));
ck("audit/full-axioms/"+d.name,I.FULL.includes("#print axioms "+d.qualified));
}
ck("source/import",I.SOURCE.startsWith("import P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenOuterFourEntry\n"));
ck("source/own-count",A.declarations.length===7);
ck("source/used-count",A.used_contracts.length===152);
ck("source/complete-contracts",all.length===159);
ck("source/no-unverified-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(P.scanLean(I.SOURCE)));
ck("source/no-extra-caller",req("seventeen_high_eighteen_kappa_zero_a").arity===17);
const parent=PA.declarations.find(d=>d.name==="seventeen_high_eighteen_outer_four_entry");
ck("source/whole-parent-first",req("seventeen_high_eighteen_kappa_zero_a").type==="("+parent.type+") ∧\n    SeventeenHighEighteenKappaZeroAData L W P a r u v q h p g b");
ck("source/parent-contract",eq(A.original17_parent,parent));
ck("source/parent-used",A.used_contracts.some(d=>eq(d,parent)));
ck("source/parent-proof-application",I.SOURCE.includes("have retained := seventeen_high_eighteen_outer_four_entry\n    L W P J a r u v q h p g b c e f old"));
ck("source/retention-pair",I.SOURCE.includes("refine ⟨retained, ?_⟩"));
ck("source/same-original-supplier",I.SOURCE.includes("have zeroRetained := seventeen_high_eighteen_zero_incoming\n    L W P J a r u v q h p g b c e f old"));
ck("source/same-count-walk",I.SOURCE.includes("supplied.2 count positive bounded walk eighteen"));
ck("source/original-index-bound",I.SOURCE.includes("have eight : 8 ≤ i + 2 * count := by omega"));
ck("source/four-terminal-zero",I.SOURCE.includes("intro regularNine uOutZero vOutOne nextVFourteen kappaZero"));
const scalar=req("growing_eight_eight_four_eight_profile"),low=req("growing_low_outputs_equal"),act=req("actual_kappa_zero_a_profile"),profile=req("EighteenKappaZeroAProfileAt");
for(const token of ["GrowingAWindow v w x c0 c1 b0 c2 b1 b2 c3 b3 8 8","GrowingAWindow w x y c1 c2 b1 c3 b2 b3 c4 b4 8 4","GrowingAWindow x y z c2 c3 b2 c4 b3 b4 c5 b5 4 8"])ck("scalar/window/"+token,scalar.header.includes(token));
for(const token of ["let t := x - 9 * c3","have tBound : t ≤ 4","have firstBackMatched : b0 = (v + c2) / 10","by_cases nine : v = 9","by_cases nine : z = 9"])ck("scalar/proof/"+token,scalar.body.includes(token));
ck("scalar/low-both",low.header.includes("(leftLow : rs ≤ 8) (rightLow : rn ≤ 8)"));
ck("scalar/nine-retained",low.body.includes("by_cases nine : y = 9"));
ck("profile/existential",profile.body.startsWith("∃ t, t ≤ 4 ∧"));
ck("profile/same-actual-cuts",(profile.body.match(/carry a \(L - /g)||[]).length===5);
for(const token of ["incoming.2.2.1","incoming.1.1.2.1","incoming.1.1.2.2.1","incoming.2.2.2.2.2","first.2.2.2.2.2.2","second.2.2.2.2.2.2","third.2.2.2.2.2.2"])ck("supply/projection/"+token,act.body.includes(token));
for(const n of S.normalizations)ck("supply/index/"+n,act.body.replace(/\s+/g,"").includes(n.replace(/\s+/g,"")));
ck("supply/terminal-count",S.terminal.length===4);
ck("supply/no-new-inlets",S.new_caller_inlets.length===0&&S.selected_ancestor_rows.length===0&&S.forced_bit_choices.length===0);
ck("supply/rows",eq(S.r_values,[8,8,4,8]));
const copied=A.copied_private[0];ck("donor/literal",clean(req(copied.name).declaration)===clean(copied.declaration));
ck("donor/owner",copied.owner.git_blob==="d30128ee14793a226d73aad291f80065328ea30c");
const primitive=A.primitive_carry;ck("primitive/unchanged",owners[primitive.source.git_blob].slice(primitive.offset_utf16,primitive.end_utf16)===primitive.body);
ck("inverse/add-only",V.operation==="ADD_NEW_MODULE_PRESERVE_ALL_PARENTS"&&eq(V.preimage,H.ident(""))&&eq(V.postimage,H.ident(I.SOURCE))&&V.forward.offset_utf16===0&&V.forward.delete===""&&V.forward.text===I.SOURCE&&V.reverse.offset_utf16===0&&V.reverse.text===I.SOURCE&&V.reverse.replace_with==="");
ck("scope/open",G.P196==="OPEN"&&G.execution.lean===0&&G.execution.native===0&&G.execution.enumeration===0&&G.execution.new_admissions===0);
return{schema:"p196.manager365.kappa-zero.author-source-check.v1",source:H.ident(I.SOURCE),public:pc,full:fc,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,complete_contracts:actual,mathematical_topics:G.topics,status:"SOURCE_API_SCOPE_REVIEW_ONLY_UNCOMPILED",execution:{lean:0,native:0,host:0,provider:0,enumeration:0,new_admissions:0},P196:"OPEN"};
}
