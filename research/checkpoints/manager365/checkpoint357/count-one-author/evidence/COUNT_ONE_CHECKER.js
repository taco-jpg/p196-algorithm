function check(I,M){
const {H,P}=Function(I.TOOLS)(),A=JSON.parse(I.API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),C=JSON.parse(I.CONSTRUCTION),checks=[];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})}),norm=s=>P.scanLean(s).replace(/\s+/g," ").trim(),clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
for(const [role,id]of Object.entries(M.roles))ck("identity/"+role,eq(H.ident(I[role]),id));
const all=[...A.declarations,...A.used_contracts],owners=new Set(all.map(d=>d.owner));
ck("contracts/counts",A.declarations.length===11&&A.used_contracts.length===193&&all.length===204&&owners.size===54);
for(const d of all){const raw=I["OWNER_"+d.owner];if(typeof raw!=="string")throw Error("MISSING_OWNER:"+d.owner);const actual=P.apiDecl(raw,d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);for(const k of Object.keys(actual))ck("contract/"+d.qualified+"/"+k,eq(actual[k],d[k]));}
const own=n=>{const d=A.declarations.find(x=>x.name===n);if(!d)throw Error("MISSING_DECL:"+n);return d;};
const earlier=own("KappaZeroCountOneEarlierAt"),local=own("actual_before_kappa_zero_first"),supply=own("supplied_count_one_entry"),data=own("SeventeenHighEighteenKappaZeroCountOneData"),end=own("seventeen_high_eighteen_kappa_zero_count_one");
ck("source/selected-pin",H.ident(I.SOURCE).git_blob==="379b2d479e066924ae755512b8dac86a81861ca5");
ck("source/one-direct-import",eq(A.direct_imports.map(x=>x.git_blob),["c728086b4d78034e81956d5b961bc714833aa6cd"]));
ck("source/no-new-unsound-token",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(P.scanLean(I.SOURCE)));
ck("source/arity",eq([earlier.arity,local.arity,supply.arity,data.arity,end.arity],[10,20,33,12,17]));
ck("source/original17-binders",end.binders===A.original17_parent.binders&&eq(end.args,A.original17_parent.args));
ck("source/whole-parent-type",norm(end.type)===norm("("+A.original17_parent.type+") ∧ "+data.name+" "+data.args.join(" ")));
ck("source/whole-parent-first",end.body.includes("have retained := seventeen_high_eighteen_kappa_zero_count_two_predecessor")&&end.body.includes("refine ⟨retained, ?_⟩"));
for(const cp of A.copied_private){const current=own(cp.name),donor=P.apiDecl(I["OWNER_"+cp.owner],cp.name,cp.owner);ck("copy/"+cp.name,current.declaration===cp.declaration&&clean(donor.declaration)===cp.declaration);}
ck("copy/six",A.copied_private.length===6);
const count=s=>{const bs=P.assertionBlocks(s);let args=0,bodies=0,terminal=0;for(const b of bs){const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;let dep=0,at=-1;for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))dep++;else if(")]}".includes(t[j]))dep--;else if(dep===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}}if(at<0)throw Error("NO_ASSIGNMENT");const body=t.slice(at+2);if(/\brfl\b/.test(body)||/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(body))bodies++;if(/^\s*by\s+(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(body))terminal++;}return{counts:[bs.length,args,bodies],terminal};};
const pc=count(I.PUBLIC),fc=count(I.FULL),pp=count(I.PARENT_FULL);ck("audit/public-counts",eq(pc.counts,[3,39,2]),pc);ck("audit/full-counts",eq(fc.counts,[609,6695,356]),fc);ck("audit/full-terminal",fc.terminal===350);ck("audit/parent-counts",eq(pp.counts,[606,6656,354]));
const pub=G.public_prefix+G.public_examples.map((x,i)=>x.text+"\n\n"+G.public_suffix_queries[i]).join("\n\n")+"\n";
ck("audit/public-exact-reconstruction",pub===I.PUBLIC);
ck("audit/full-exact-reconstruction",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL);
ck("audit/corrected-parent",H.ident(I.PARENT_FULL).git_blob==="fe7020833bc79faf44ad4901735b695bc61b720f"&&eq(H.ident(I.PARENT_FULL),G.parent_full));
const ownPublic=[earlier,data,end];for(let i=0;i<3;i++){ck("audit/public-example/"+i,G.public_examples[i].qualified===ownPublic[i].qualified&&G.public_examples[i].text===P.publicExample(ownPublic[i]));ck("audit/own-query/"+i,G.public_suffix_queries[i]==="#print axioms "+ownPublic[i].qualified);}
const bs=P.assertionBlocks(I.FULL),parents=P.assertionBlocks(I.PARENT_FULL),pbs=P.assertionBlocks(I.PUBLIC);
for(let i=0;i<parents.length;i++)ck("audit/parent-assertion/"+i,bs[i]===parents[i]);
for(let i=0;i<3;i++)ck("audit/new-assertion/"+i,bs[parents.length+i]===pbs[i]);
const ownOpen="open "+end.namespace+"\n";for(const role of["PUBLIC","FULL"]){const pos=I[role].indexOf(G.public_examples[0].text);ck("scope/"+role+"/own-open-before-first",I[role].indexOf(ownOpen)>=0&&I[role].indexOf(ownOpen)<pos);ck("scope/"+role+"/original-import",I[role].startsWith("import P196."+end.namespace+"\n"));}
const p=A.primitive_carry;ck("primitive/carry-span",I["OWNER_"+p.source.git_blob].slice(p.offset_utf16,p.end_utf16)===p.body);ck("primitive/carry-identity",eq(H.ident(p.body),p.identity));

const structures=[
["same-count-guard",supply.header.includes("(countOne : count = 1) (index : s = i + 2 * count)")],
["same-exit",supply.header.includes("(sameExit : 3 + k = s + 1)")],
["same-system",supply.body.includes("have system := old.1.1.1")],
["original-index-seven",supply.body.includes("original_high_index_seven")&&own("original_high_index_seven").body.includes("qSix : q 6 = 8 ∨ q 6 = 17")],
["last-A-room",supply.body.includes("have lastA := incoming.1.1.2.2.1")&&supply.body.includes("have room := lastA.2.1")],
["existing-last-step",supply.body.includes("have last := incoming.2.1")&&supply.body.includes("system eight room last.1 beforeMiddle")],
["original-before",supply.body.includes("before (i - 4) (by omega)")&&supply.body.includes("3 + (i - 4) = s - 3")],
["same-R-supplier",supply.body.includes("incoming.2.2.2.2.2 regularNine uOutZero vOutOne nextVFourteen")],
["current-real-R",local.body.includes("actual_ng_cell W r (s - 2) ar endR")],
["current-real-Q",local.body.includes("actual_growing_cell W q (s - 2) aq endQ")],
["actual-previous-quotient",local.body.includes("folded_carry_transition q W (s - 3)")],
["actual-far-quotient",local.body.includes("folded_carry_transition q W (s - 4)")],
["current-cut-index",local.body.includes("u (s - 2) = 16 ∧ carry u (s - 2 + 1) = 1 ∧ carry v (s - 2 + 1) = 1")],
["both-Q-modes",local.body.includes("q (s - 3) = 8 ∨ q (s - 3) = 17")],
["H-lower-seven",local.body.includes("have previousHLower : 7 ≤ h (s - 3)")],
["same-prior-G",local.body.includes("have previousG : g (s - 3) = 9 := priorNine.1.1.1")],
["prior-H-P-cells",local.body.includes("actual_ng_cell P h (s - 3)")&&local.body.includes("actual_ng_cell P p (s - 3)")],
["complete-prior-flat",local.body.includes("have flat : FlatNineAt P h p g (s - 3)")&&local.body.includes("priorNine.1.1")],
["far-one-ten",local.body.includes("q (s - 4) = 1 ∨ q (s - 4) = 10")],
["profile-eight",earlier.body.includes("q (s - 3) = 8 ∧ r (s - 3) = 8")&&earlier.body.includes("u (s - 3) = 16 ∧ v (s - 3) = 13")],
["profile-seventeen",earlier.body.includes("q (s - 3) = 17 ∧ r (s - 3) = 9")&&earlier.body.includes("u (s - 3) = 18 ∧ v (s - 3) = 18")],
["existing-count-bound",data.body.includes("EighteenKappaZeroAProfileAt")&&data.body.includes("count ≤ 2 ∧")],
["conditional-count-one",data.body.includes("(count = 1 → 7 ≤ i ∧")],
["selected-walk-retained",end.body.includes("supplied.2 count positive bounded walk eighteen")],
["no-new-inlet",S.new_caller_inputs===0&&S.existing_guards.length===5&&eq(S.original_inputs.args,end.args)],
["no-extra-flat-premise",!local.header.includes("(flat :")&&!supply.header.includes("(flat :")],
["new-result-not-exclusion",!earlier.body.includes("False")&&T.remaining.length===3]
];for(const[id,pass]of structures)ck("source-structure/"+id,pass);
ck("supply/original-header",S.original_inputs.header===end.header);
for(const d of[local,supply])ck("supply/private-header/"+d.name,S.private_suppliers.some(x=>x.name===d.name&&x.arity===d.arity&&x.header===d.header));
ck("supply/physical-bindings",S.bindings.length===12&&S.preservation.room_derived&&S.preservation.same_selected_walk&&S.preservation.no_second_high_transport&&!S.preservation.carry_selector_added&&!S.preservation.earlier_flat_premise_added);
ck("argument/topics",T.topics.length===18&&T.topics.every(x=>x.length===2&&x[0]&&x[1]));
ck("construction/copied-declarations",eq(C.literal_private_declarations,A.copied_private));
ck("construction/repaired-parent",C.audit_parent.selected===G.parent_full.git_blob&&C.audit_parent.parent_assertions_retained===606);
ck("inverse/base-empty",eq(H.ident(""),V.before));
ck("inverse/add",V.forward.offset===0&&V.forward.delete===""&&V.forward.insert===I.SOURCE);
ck("inverse/remove",V.inverse.offset===0&&V.inverse.delete===I.SOURCE&&V.inverse.insert==="");
ck("inverse/after-identity",eq(H.ident(V.forward.insert),V.after)&&eq(V.after,H.ident(I.SOURCE)));
const forward="".slice(0,V.forward.offset)+V.forward.insert+"".slice(V.forward.offset+V.forward.delete.length);
const restored=forward.slice(0,V.inverse.offset)+V.inverse.insert+forward.slice(V.inverse.offset+V.inverse.delete.length);
ck("inverse/exact-round-trip",forward===I.SOURCE&&restored==="");
const peer=JSON.parse(I.PARENT_PEER_RECEIPT);ck("dependency/c728-repaired-peer",peer.complete.git_blob==="2c9f824c72a70c2765abcc693af6f079ed99428e");
ck("qualification/source-only",T.status==="SOURCE_ONLY_UNCOMPILED"&&S.status==="SOURCE_ONLY_UNCOMPILED"&&T.execution.native===0&&T.execution.new_admissions===0);
return{schema:"p196-count-one-author-source-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",source:H.ident(I.SOURCE),public:H.ident(I.PUBLIC),full:H.ident(I.FULL),api:H.ident(I.API),inputs:Object.keys(M.roles).length,contracts:all.length,own:A.declarations.length,imported:A.used_contracts.length,owners:owners.size,topics:T.topics.length+S.bindings.length,mathematical_source_structure_checks:structures.length,total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,qualification:"Literal source/API/audit/supply/inverse verification only. This report is not a Lean compilation, emitted-axiom report, original kernel replay, branch exclusion or proof of P196."};
}
