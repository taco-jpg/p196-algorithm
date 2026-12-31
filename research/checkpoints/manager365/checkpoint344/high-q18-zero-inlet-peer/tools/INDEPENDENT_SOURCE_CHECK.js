function check(I,M){
const {H,P}=Function(I.ROOT_HELPER)(),A=JSON.parse(I.API),PA=JSON.parse(I.PARENT_API),PD=JSON.parse(I.PARENT_PEER_DECISION),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,pass,detail={})=>checks.push({id,pass:!!pass,...detail}),norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
const owners={};for(const e of M.inputs){ck("input/"+e.role,eq(H.ident(I[e.role]),e.identity));owners[e.identity.git_blob]=I[e.role];}
const contracts=[...A.declarations,...A.used_contracts],copied=[];
for(const c of contracts){const got=P.apiDecl(owners[c.owner],c.name,c.owner);copied.push(got);for(const field of Object.keys(got))ck("contract/"+c.qualified+"/"+field,eq(got[field],c[field]));}
ck("contracts/count",contracts.length===104);ck("own/count",A.declarations.length===5);ck("used/count",A.used_contracts.length===99);
const publicOwn=A.declarations.filter(c=>!c.header.startsWith("private "));ck("public/count",publicOwn.length===3);
const oldPublic=PA.declarations.filter(c=>!c.header.startsWith("private "));
for(const c of [...PA.used_contracts,...oldPublic])ck("parent/contract-retained/"+c.qualified,A.used_contracts.some(d=>eq(d,c)));
const pub=P.assertionBlocks(I.PUBLIC),full=P.assertionBlocks(I.FULL),previous=P.assertionBlocks(I.PARENT_FULL);
function counts(B){let args=0,body=0,terminal=0;for(const b of B){const x=P.scanLean(b),rest=x.slice(x.indexOf("example")+7).trim();args+=P.binderArgs(rest.slice(0,P.topColon(rest))).length;const proof=x.slice(x.indexOf(":=")+2);if(/\brfl\b/.test(proof)||/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))body++;if(/exact\s+(?:Iff\.)?rfl\s*$/.test(x))terminal++;}return {assertions:B.length,arguments:args,complete_body_assertions:body,terminal_exact_rfl_subset:terminal};}
const pc=counts(pub),fc=counts(full);ck("audit/public-inventory",eq([pc.assertions,pc.arguments,pc.complete_body_assertions],[3,40,2]));
ck("audit/full-inventory",eq([fc.assertions,fc.arguments,fc.complete_body_assertions],[492,5087,282]));
ck("audit/full-terminal-rfl-subset",fc.terminal_exact_rfl_subset===276);
ck("audit/parent-count",previous.length===489);
for(let n=0;n<previous.length;n++)ck("audit/literal-parent/"+n,full[n]===previous[n]);
for(let n=0;n<publicOwn.length;n++){const d=publicOwn[n],e=P.publicExample(d);ck("audit/public/"+d.name,norm(pub[n])===norm(e));ck("audit/full/"+d.name,norm(full[489+n])===norm(e));ck("audit/public-query/"+d.name,new RegExp("^#print axioms "+d.qualified.replace(/\./g,"\\.")+"\\s*$","m").test(I.PUBLIC));ck("audit/full-query/"+d.name,new RegExp("^#print axioms "+d.qualified.replace(/\./g,"\\.")+"\\s*$","m").test(I.FULL));}
const top=A.declarations.find(d=>d.name==="seventeen_high_eighteen_zero_inlet"),parent=A.original17_parent;
ck("parent/type-bound",eq(parent,P.apiDecl(owners[parent.owner],parent.name,parent.owner)));
ck("parent/literal-binders",top.binders===parent.binders);
ck("parent/complete-first",norm(top.type)===norm("("+parent.type+") ∧ SeventeenHighEighteenZeroInletData L W P a r u v q h p g"));
ck("parent/original17",eq(top.args,["L","W","P","J","a","r","u","v","q","h","p","g","b","c","e","f","old"]));
ck("parent/called-once",(top.body.match(/\bseventeen_high_eighteen_ancestor_cut\b/g)||[]).length===1);
ck("parent/same-supplied-count",top.body.includes("supplied.2 count positive bounded walk eighteen"));
ck("parent/actual-r-bound",top.body.includes("DecimalDigits.carry_bounded r W ar.2.2.1")&&top.body.includes("cut.2.2.1.2.1"));
const zero=A.declarations.find(d=>d.name==="HighEighteenAncestralZeroInletAt"),aux=A.declarations.find(d=>d.name==="actual_regular_nine_r_inlet_zero"),scalar=A.declarations.find(d=>d.name==="growing_thirteen_eighteen_preceding_bound");
ck("zero/whole-cut-first",zero.body.startsWith("HighEighteenAncestralCutAt L W P a r u v q h p g s ∧"));
ck("zero/exact-four-guards",norm(zero.body).endsWith(norm("(q (s + 1) = 9 → carry u (s + 1) = 0 → carry v (s + 1) = 1 → v (s + 1) = 14 → carry r s = 0)")));
ck("scalar/exact-shared-windows",scalar.binders.includes("GrowingAWindow w x y c0 c1 b0 c2 b1 b2 c3 b3 rp 13")&&scalar.binders.includes("GrowingAWindow x y z c1 c2 b1 c3 b2 b3 c4 b4 13 18"));
ck("scalar/result",scalar.type==="rp ≤ 15");
ck("scalar/prior-reflected-retained",scalar.body.includes("earlierBack")&&scalar.body.includes("earlierRemainderBound"));
ck("actual/same-window-projections",aux.body.includes("previousA := cut.2.1")&&aux.body.includes("currentA := cut.2.2.1"));
ck("actual/subtractions-after-positivity",aux.body.indexOf("previousPositive")<aux.body.indexOf("rw [previousPrevious"));
ck("actual/seventeen-specialization",aux.body.includes("(carry a (L - (s + 2))) 17 previousWindow currentWindow"));
const primitive=A.primitive_carry,foundation=owners[primitive.source.git_blob||primitive.source];
ck("primitive/carry-body",typeof foundation==="string"&&foundation.slice(primitive.offset_utf16,primitive.end_utf16)===primitive.body);
ck("primitive/carry-identity",eq(H.ident(primitive.body),primitive.identity));
ck("parent/peer-source",PD.selected.source.git_blob==="40d638cd6b687b7dca3bf314f6596957efcd5795");
ck("parent/peer-status",PD.status==="PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
ck("parent/peer-bound",PD.verification.independent_total===4941&&PD.verification.independent_passed===4941&&PD.verification.author_report_byte_exact===true);
const src=P.scanLean(I.SOURCE);ck("source/no-forbidden",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(src));
ck("source/only-parent-import",eq([...src.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1].trim()),["P196.Direct196Nongrowth.TwoEntryDirectFlatHighEighteenAncestorCut"]));
for(const[k,v]of Object.entries(A.execution))ck("execution/"+k,v===0);
return {schema:"p196.manager365.high_q18_exclusion_source_peer_report.v1",status:"SOURCE_DATA_ONLY_UNCOMPILED",source:H.ident(I.SOURCE),public:H.ident(I.PUBLIC),full:H.ident(I.FULL),counts:{total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length},audit_counts:{public:pc,full:fc},contracts:copied,checks,failed:checks.filter(x=>!x.pass),scope:"Independent source/API review of the exact guarded Rin0 consequence; no actual196 occurrence or global closure.",execution:{lean:false,native:0,host:0,providers:0,scalar_enumeration:0}};
}