
return function check(I,M){
const {H,P}=Function(I.ROOT_HELPER)(),checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd(),owners={};
for(const x of M.inputs){ck("identity/"+x.role,eq(H.ident(I[x.role]),x.identity));owners[x.identity.git_blob]=I[x.role];}
const math=JSON.parse(I.MATH),unique=new Map(),stages=[];
const count=s=>{const blocks=P.assertionBlocks(s);let args=0,bodies=0,terminal=0;for(const b of blocks){const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;const split=(()=>{let depth=0;for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))depth++;else if(")]}".includes(t[j]))depth--;else if(depth===0&&t[j]===":"&&t[j+1]==="=")return j;}throw Error("NO_TOP_LEVEL_ASSERTION_ASSIGNMENT");})();const p=t.slice(split+2);if(/\brfl\b/.test(p)||/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(p))bodies++;if(/^\s*by\s+(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(p))terminal++;}return{counts:[blocks.length,args,bodies],terminal};};

for(const stage of M.stages){
const n=stage.name,get=k=>I[stage.map[k]],A=JSON.parse(get("API")),V=JSON.parse(get("INVERSE")),src=get("SOURCE"),pub=get("PUBLIC"),full=get("FULL"),parent=get("PARENT_SOURCE"),pfull=get("PARENT_FULL"),pc=count(pub),fc=count(full),pfc=count(pfull);
for(const d of [...A.declarations,...A.used_contracts]){const key=d.owner+":"+d.qualified;if(unique.has(key))ck(n+"/shared-contract/"+d.qualified,eq(unique.get(key),d));else unique.set(key,d);}
ck(n+"/public-counts",eq(pc.counts,A.counts.public),pc);ck(n+"/full-counts",eq(fc.counts,A.counts.full),fc);ck(n+"/parent-counts",eq(pfc.counts,A.counts.parent),pfc);ck(n+"/terminal-inventory",fc.terminal===({"449":305,"450":307,"451":309})[n]);
const publics=A.declarations.filter(d=>!d.header.startsWith("private ")),blocks=P.assertionBlocks(pub);
ck(n+"/public-inventory",publics.length===3&&blocks.length===3);
for(let j=0;j<publics.length;j++){const d=publics[j],ex=P.publicExample(d);ck(n+"/public/"+d.name,P.scanLean(blocks[j]).replace(/\s+/g," ").trim()===P.scanLean(ex).replace(/\s+/g," ").trim());const fullExample=d.kind==="theorem"?ex.replace(/^example\n/,"example "):ex.replace("↔\n    (","↔\n  (");ck(n+"/full/"+d.name,full.includes(fullExample));ck(n+"/axiom-queries/"+d.name,pub.includes("#print axioms "+d.qualified)&&full.includes("#print axioms "+d.qualified));}
const ep=A.declarations.at(-1),data=A.declarations.at(-2),pred=A.declarations.find(d=>/^EighteenOuter/.test(d.name)),pa=A.original17_parent;
ck(n+"/original17",ep.arity===17&&eq(ep.args,pa.args)&&ep.binders===pa.binders);
ck(n+"/whole-parent-first",ep.type==="("+pa.type+") ∧\n    "+data.name+" L W P J a r u v q h p g b c e f");
ck(n+"/parent-reference",A.used_contracts.some(d=>eq(d,pa)));
for(const t of ["L W P J a r u v q h p g b c e f old","refine ⟨retained, ?_⟩","retained.2 k hk exited before i data","supplied.2 count positive bounded walk eighteen","intro regularNine uOutZero vOutOne nextVFourteen kappa","intro bHigh aFirst bFirst aLast cLow","incoming.2.2 regularNine uOutZero vOutOne nextVFourteen kappa"])ck(n+"/same-supply/"+t,ep.body.includes(t));
ck(n+"/retained-guards",data.body.includes("carry r (i + 2 * count + 1) = 1 →")&&data.body.includes("carry c (i + 2 * count - 1) = 0 →"));
ck(n+"/no-escape",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|by_contra)\b/.test(P.scanLean(src)));
ck(n+"/source-reconstruction",V.source.parts.map(p=>p.text).join("")===src);
ck(n+"/parent-unmodified",V.parent.body===parent&&V.parent.mutation===false&&eq(V.parent.source,H.ident(parent)));
ck(n+"/audit-reconstruction",V.audit.first_import.new+pfull.slice(V.audit.first_import.old.length)+V.audit.appended_suffix===full);
const trimmed=full.slice(0,-V.audit.appended_suffix.length);
ck(n+"/audit-inverse",full.endsWith(V.audit.appended_suffix)&&V.audit.first_import.old+trimmed.slice(V.audit.first_import.new.length)===pfull);
for(const d of A.copied_private){const oldOwner=d.source??d.owner.git_blob,newD=A.declarations.find(x=>x.name===d.name),oldD=P.apiDecl(owners[oldOwner],d.name,oldOwner);ck(n+"/donor/"+d.name,clean(newD.declaration)===clean(oldD.declaration)&&clean(d.declaration)===clean(oldD.declaration));}
const primitive=A.primitive_carry;ck(n+"/primitive",owners[primitive.source.git_blob].slice(primitive.offset_utf16,primitive.end_utf16)===primitive.body&&eq(H.ident(primitive.body),primitive.identity));
if(V.adaptations)for(const [label,ad]of Object.entries(V.adaptations)){let value=ad.before;for(let j=0;j<ad.operations.length;j++){const op=ad.operations[j];ck(n+"/adapt-before/"+label+"/"+j,eq(H.ident(value),op.before_identity));for(const s of op.spans.slice().reverse()){ck(n+"/adapt-span/"+label+"/"+j+"/"+s.before_offset,value.slice(s.before_offset,s.before_offset+s.before.length)===s.before);value=value.slice(0,s.before_offset)+s.after+value.slice(s.before_offset+s.before.length);}ck(n+"/adapt-after/"+label+"/"+j,eq(H.ident(value),op.after_identity));}ck(n+"/adapt-forward/"+label,value===ad.after);for(const op of ad.operations.slice().reverse())for(const s of op.spans.slice().reverse()){ck(n+"/adapt-reverse-span/"+label+"/"+s.after_offset,value.slice(s.after_offset,s.after_offset+s.after.length)===s.after);value=value.slice(0,s.after_offset)+s.before+value.slice(s.after_offset+s.after.length);}ck(n+"/adapt-reverse/"+label,value===ad.before);}
const f=A.declarations.find(d=>/^actual_(zero|five|six)_.*four_(impossible|prior_bound)$/.test(d.name)),actual=A.declarations.find(d=>/^actual_entry_outer_four_one_b_(nine|four|eight)_impossible$/.test(d.name));
for(const t of ["actual_growing_cell J f n","actual_growing_cell J f (n + 5)","folded_carry_transition f J (n - 1)","have actualPriorBack := prior.2","rcases crossing with firstCross | secondCross"])ck(n+"/F-same/"+t,f.body.includes(t));
ck(n+"/F-room",f.header.includes("(positive : 0 < n) (room : n + 5 < J)"));
for(const t of ["have fullRoom := lateOuter.2.1","rcases earlyB.2.2.1 with ⟨ab, endB, mapB","rcases earlyC.2.2.1 with ⟨ac, endC, mapC","af, endF, mapF","actual_ng_cell L b (s - 6)","actual_ng_cell L c (s - 6)","actual_ng_cell L e (s - 6)"])ck(n+"/actual/"+t,actual.body.includes(t));
stages.push({name:n,api:A,endpoint:ep,data,predicate:pred,f,actual,public:pc,full:fc});
}
const contracts=[];for(const [key,d]of unique){const got=P.apiDecl(owners[d.owner],d.name,d.owner);got.body=clean(got.body);got.declaration=clean(got.declaration);for(const field of Object.keys(got))ck("contract/"+key+"/"+field,eq(got[field],d[field]));contracts.push({name:d.qualified,owner:d.owner,declaration:H.ident(got.declaration)});}

const [s449,s450,s451]=stages;
for(const s of [s449,s450]){
ck(s.name+"/before-room-order",s.endpoint.body.indexOf("have eight : 8 ≤ i + 2 * count")<s.endpoint.body.indexOf("before (i + 2 * count - 7)"));
ck(s.name+"/before4",s.endpoint.body.includes("before (i + 2 * count - 7) (by omega)")&&s.endpoint.body.includes("rw [earlierIndex] at earlierBand"));
for(const t of ["have farQValues :","q (s - 5) = 0 ∨ q (s - 5) = 3 ∨ q (s - 5) = 12","r (s - 5) = 9 ∨ r (s - 5) = 14","r (s - 5) = 15 ∨ r (s - 5) = 16","have farRShift : r (s - 5) = 9 + a (s - 6)","a (s - 6) = 0 ∨ a (s - 6) = 5","a (s - 6) = 6 ∨ a (s - 6) = 7"])ck(s.name+"/retained-alternatives/"+t,s.actual.body.includes(t));
}
for(const t of ["have zeroOrdinary : f n + carry f n = 10 * carry f (n + 1)","f n = 6 ∨ f n = 15","f n = 3 ∨ f n = 12"])ck("449/F/"+t,s449.f.body.includes(t));
for(const t of ["have farANine : a (s - 5) = 9","have eFarSeven : e (s - 5) = 7","have eDeepZero : e (s - 6) = 0","apply actual_zero_seven_seven_five_twelve_four_impossible J f e (s - 6)"])ck("449/math/"+t,s449.actual.body.includes(t));
ck("449/survivors",s449.predicate.body.includes("b (s - 5) ≠ 9")&&s449.predicate.body.includes("a (s - 5) = 9 ∧ b (s - 5) = 4")&&s449.predicate.body.includes("a (s - 5) = 18 ∧ b (s - 5) = 8"));
const prefix=s449.api.adapted_proof_prefix,oldPrefix=P.apiDecl(owners[prefix.from_owner.git_blob],prefix.from_name,prefix.from_owner.git_blob);
ck("449/literal-prefix",oldPrefix.body.startsWith(prefix.prefix)&&s449.actual.body.startsWith(prefix.prefix)&&eq(H.ident(prefix.prefix),prefix.identity));
ck("450/before5",s450.endpoint.body.includes("before (i + 2 * count - 8) (by omega)")&&s450.endpoint.body.includes("rw [farIndex] at farBand"));
for(const t of ["f n = 4 ∨ f n = 13","f n = 1 ∨ f n = 10"])ck("450/F/"+t,s450.f.body.includes(t));ck("450/F-bound",s450.f.type==="e n ≤ 14");
for(const t of ["have eFarFive : e (s - 5) = 5","have eDeepBound : e (s - 6) ≤ 14","have aDeepZero : a (s - 6) = 0","have qFarZero : q (s - 5) = 0","have hFarTwelve : h (s - 5) = 12","have deepQ := folded_carry_transition q W (s - 6)","have actualDeepReflected := deepQ.2"])ck("450/math/"+t,s450.actual.body.includes(t));
ck("450/survivor",s450.predicate.body.startsWith("EighteenOuterFourNormalFarBAt L a b s ∧")&&s450.predicate.body.includes("a (s - 5) = 18 ∧ b (s - 5) = 8"));
for(const t of ["f n = 5 ∨ f n = 14","f n = 2 ∨ f n = 11"])ck("451/F/"+t,s451.f.body.includes(t));ck("451/F-bound",s451.f.type==="e n ≤ 15");
for(const t of ["have bDeepLarge : 9 ≤ b (s - 6)","have cDeepLarge : 14 ≤ c (s - 6)","have eDeepLarge : 17 ≤ e (s - 6)","have eDeepSmall : e (s - 6) ≤ 15","actual_six_seven_five_twelve_four_prior_bound J f e (s - 6)"])ck("451/math/"+t,s451.actual.body.includes(t));
ck("451/t1-only-rejected-branch",s451.endpoint.body.indexOf("have nonzero :")<s451.endpoint.body.indexOf("obtain ⟨tOne, farEight⟩ := farSupply backZero")&&s451.endpoint.body.indexOf("obtain ⟨tOne, farEight⟩ := farSupply backZero")<s451.endpoint.body.indexOf("have backOne :"));
ck("451/exact-E14",s451.predicate.body==="carry e s = 0 ∧ carry e (L - s) = 1 ∧ e s = 14 ∧\n  carry e (s + 1) = 1 ∧ carry e (L - (s + 1)) = 0");
ck("451/no-surviving-t1",!s451.predicate.body.includes("carry b")&&!s451.data.body.includes("carry b (i + 2 * count - 3) = 1"));
ck("scope/three-authors",M.author_reproductions.length===3&&M.author_reproductions.every(r=>r.byte_exact&&r.counts.failed===0));
ck("scope/topics",math.topics.length===35&&math.P196==="OPEN"&&math.execution.native===0&&math.execution.new_admissions===0);
return{schema:"p196.root365.r449-r450-r451.independent-source-report.v1",status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_SOURCE_SCOPE_ONLY_UNCOMPILED":"CHANGES_REQUESTED_SOURCE_OBSERVER",counts:{checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,complete_distinct_contracts:contracts.length,inputs:M.inputs.length,mathematical_topics:math.topics.length},failed:checks.filter(x=>!x.pass),checks,contract_inventory:contracts,stages:stages.map(s=>({name:s.name,source:s.api.selected.source,public:s.public,full:s.full})),author_reproductions:M.author_reproductions,qualification:"Text/API/inverse/source review only. No Lean parsing, elaboration, emitted axiom output or native admission.",execution:math.execution,P196:"OPEN"};
};
