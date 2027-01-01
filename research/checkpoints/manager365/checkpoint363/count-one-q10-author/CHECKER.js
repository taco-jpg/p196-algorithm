function checkSeventeenTen(I,M) {
 const {H,P}=Function(I.TOOLS)(), checks=[], ids={}, byOwner={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 const clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 for(const [role,id]of Object.entries(M.inputs)){
  ck("input/"+role+"/present",typeof I[role]==="string");
  if(typeof I[role]==="string"){ids[role]=H.ident(I[role]);byOwner[ids[role].git_blob]=I[role];ck("input/"+role+"/identity",eq(ids[role],id));}
 }
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),G=JSON.parse(I.GENERATOR);
 const V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),R=JSON.parse(I.PARENT_RECEIPT),N=JSON.parse(I.PROPOSAL);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenTenRestriction";
 const own=n=>A.declarations.find(d=>d.name===n);
 const pre=own("KappaZeroCountOneSeventeenTenAt"),loc=own("actual_count_one_seventeen_ten");
 const con=own("KappaZeroCountOneSeventeenTenConsumerAt"),data=own("SeventeenHighEighteenKappaZeroCountOneSeventeenTenData"),end=own("seventeen_high_eighteen_kappa_zero_count_one_seventeen_ten");
 const oldData=B.declarations.find(d=>d.name==="SeventeenHighEighteenKappaZeroCountOneSeventeenReversedRExcludedData");
 const oldEnd=B.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_r_excluded");
 const all=[...A.declarations,...A.used_contracts],inherited=[...B.declarations,...B.used_contracts];
 ck("source/exact",ids.SOURCE.git_blob==="a7a6bad6ef72b001513d48af34935ebd45e2f96f");
 ck("source/parent-exact",ids.PARENT_SOURCE.git_blob==="694cfb3349da2a765ac3c9c097c9402926296428");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+ns]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+ns]));
 ck("source/import",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196."+oldEnd.namespace]));
 ck("source/direct-import-identity",A.direct_imports.length===1&&A.direct_imports[0].module==="P196."+oldEnd.namespace&&eq(A.direct_imports[0].source,ids.PARENT_SOURCE));
 ck("source/options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 ck("source/forbidden",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("api/source",eq(A.source,ids.SOURCE));
 ck("api/counts",A.declarations.length===8&&A.used_contracts.length===310&&all.length===318);
 ck("api/owners66",new Set(all.map(d=>d.owner)).size===66);
 ck("api/inherited-literal",eq(A.used_contracts,inherited));
 ck("api/unique-qualified",new Set(all.map(d=>d.qualified)).size===all.length);
 for(const d of all){
  const body=byOwner[d.owner];if(typeof body!=="string")throw Error("Missing owner "+d.owner);
  const actual=P.apiDecl(body,d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const k of Object.keys(actual))ck("contract/"+d.qualified+"/"+k,eq(actual[k],d[k]));
 }
 ck("api/own-namespace",A.declarations.every(d=>d.namespace===ns&&d.qualified===ns+"."+d.name));
 ck("api/own-arities",eq(A.declarations.map(d=>d.arity),[6,6,7,12,17,14,12,17]));
 ck("api/local17",eq(loc.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","nine","room","profile","qTen"]));
 ck("api/original17",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args)&&eq(A.original17,oldEnd.args));
 ck("api/whole-parent-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/profile-first",pre.body.startsWith("KappaZeroCountOneSeventeenAPredecessorAt L W P a r u v q h p g s ∧"));
 ck("api/consumer-first",con.body.startsWith("KappaZeroCountOneSeventeenReversedRExcludedAt L W P a r u v q h p g i s j ∧"));
 ck("api/conditional-Q10",con.body.endsWith("(q (s - 4) = 10 →\n    KappaZeroCountOneSeventeenTenAt L W P a r u v q h p g s)"));
 ck("api/Data-binders-retained",data.binders===oldData.binders);
 ck("api/parent-API",eq(A.original17_parent.api,ids.PARENT_API));
 ck("api/parent-complete-receipt",eq(A.original17_parent.complete,R.complete)&&eq(A.original17_parent.receipt,ids.PARENT_RECEIPT));
 ck("api/parent-selected-source",eq(R.selected.source,ids.PARENT_SOURCE));
 ck("api/parent-endpoint",eq(A.original17_parent.endpoint,oldEnd)&&eq(A.original17_parent.data,oldData));
 ck("source/copies-three",A.copied_private.length===3&&eq(A.copied_private.map(d=>d.name),["Cell","actual_ng_cell","actual_growing_eq"]));
 for(const c of A.copied_private){
  const d=own(c.name),o=P.apiDecl(I.PARENT_SOURCE,c.name,ids.PARENT_SOURCE.git_blob);
  ck("copy/"+c.name+"/literal",clean(d.declaration)===clean(o.declaration)&&c.declaration===clean(o.declaration));
  ck("copy/"+c.name+"/hash",eq(H.ident(c.declaration),c.identity));
  ck("copy/"+c.name+"/owner",c.owner===ids.PARENT_SOURCE.git_blob&&eq(c.owner_identity,ids.PARENT_SOURCE));
  ck("copy/"+c.name+"/source-span",I.SOURCE.slice(c.source_span.offset_utf16,c.source_span.offset_utf16+c.source_span.length_utf16)===c.declaration);
  ck("copy/"+c.name+"/owner-span",I.PARENT_SOURCE.slice(c.owner_span.offset_utf16,c.owner_span.offset_utf16+c.owner_span.length_utf16)===c.declaration);
 }
 function auditCounts(body,P){
 let args=0,terminal=0,recursive=0,constructor=0;
 const blocks=P.assertionBlocks(body);
 for(const b of blocks){
  const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;
  let depth=0,at=-1;
  for(let j=0;j<t.length-1;j++){
   if("([{".includes(t[j]))depth++;
   else if(")]}".includes(t[j]))depth--;
   else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}
  }
  if(at<0)throw Error("assertion boundary");
  const proof=t.slice(at+2).trim();
  if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
  else if(/\brfl\b/.test(proof))recursive++;
  else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
 }
 return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
}

 const counts={public:auditCounts(I.PUBLIC,P),full:auditCounts(I.FULL,P),parent:auditCounts(I.PARENT_FULL,P)};
 ck("audit/public-counts",eq(counts.public,{assertions:5,arguments:72,terminal:3,recursive:0,constructor:0,complete_bodies:3}));
 ck("audit/full-counts",eq(counts.full,{assertions:664,arguments:7473,terminal:382,recursive:5,constructor:1,complete_bodies:388}));
 ck("audit/parent-counts",eq(counts.parent,{assertions:659,arguments:7401,terminal:379,recursive:5,constructor:1,complete_bodies:385}));
 for(const k of Object.keys(counts))ck("audit/API-counts/"+k,eq(counts[k],A.counts[k]));
 ck("audit/PUBLIC.autoImplicit_false",/^set_option autoImplicit false$/m.test(I.PUBLIC));
 ck("audit/PUBLIC.Elab_async_false",/^set_option Elab\.async false$/m.test(I.PUBLIC));
 ck("audit/generator.autoImplicit_false",/^set_option autoImplicit false$/m.test(G.public_prefix));
 ck("audit/generator.Elab_async_false",/^set_option Elab\.async false$/m.test(G.public_prefix));
 ck("audit/selected-public-binding",eq(A.public,ids.PUBLIC));
 ck("audit/selected-generator-binding",eq(A.generator,ids.GENERATOR));
 ck("history/first-public-omission-preserved",!/^set_option autoImplicit false$/m.test(I.FIRST_PUBLIC)&&!/^set_option Elab\.async false$/m.test(I.FIRST_PUBLIC));
 ck("parent/corrected-API",eq(R.selected.api,ids.PARENT_API));
 ck("parent/corrected-public",eq(R.selected.public,ids.PARENT_PUBLIC));
 ck("parent/correction-bound",eq(A.parent_audit_correction.correction,ids.PARENT_CORRECTION)&&A.parent_audit_correction.source_and_contracts_unchanged===true);
 ck("audit/public-generator",G.public_prefix+G.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+G.public_suffix_queries.join("\n")+"\n"===I.PUBLIC);
 ck("audit/full-generator",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL&&eq(G.parent_full,ids.PARENT_FULL));
 ck("audit/generator-source",eq(G.source,ids.SOURCE));
 const pubs=A.declarations.filter(d=>!d.header.startsWith("private "));
 ck("audit/five-public",pubs.length===5&&G.public_examples.length===5);
 for(const[i,d]of pubs.entries()){
  ck("audit/complete-own/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));
  ck("audit/query/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified&&I.SOURCE.includes("#check "+d.qualified));
 }
 const fb=P.assertionBlocks(I.FULL),pb=P.assertionBlocks(I.PARENT_FULL),ob=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<pb.length;i++)ck("audit/parent-literal/"+i,fb[i]===pb[i]);
 for(let i=0;i<ob.length;i++)ck("audit/own-appended/"+i,fb[pb.length+i]===ob[i]);
 for(const role of ["PUBLIC","FULL"]){
  const body=I[role],first=body.indexOf(P.publicExample(pre)),opened=body.indexOf("open "+ns+"\n");
  ck("audit/namespace-before/"+role,opened>=0&&first>opened);
  ck("audit/namespace-commands/"+role,body.split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 function applySpans(body,spans){
  let out=body;
  for(const x of [...spans].reverse()){
   if(out.slice(x.offset,x.offset+x.before.length)!==x.before)throw Error("Exact inverse source mismatch");
   out=out.slice(0,x.offset)+x.after+out.slice(x.offset+x.before.length);
  }
  return out;
 }
 for(const[label,part,before,after]of [
  ["data",V.data_adapter,clean(oldData.declaration),clean(data.declaration)],
  ["header",V.endpoint_header_adapter,oldEnd.header,end.header]
 ]){
  ck("inverse/"+label+"/before",eq(H.ident(before),part.before));
  ck("inverse/"+label+"/after",eq(H.ident(after),part.after));
  ck("inverse/"+label+"/forward",applySpans(before,part.spans)===after);
  ck("inverse/"+label+"/backward",applySpans(after,part.reverse_spans)===before);
  ck("inverse/"+label+"/two-spans",part.spans.length===2&&part.reverse_spans.length===2);
 }
 ck("inverse/source-parent",eq(V.source,ids.SOURCE)&&eq(V.parent,ids.PARENT_SOURCE));
 ck("inverse/copies",eq(V.copied_private,A.copied_private));
 ck("inverse/retention",Object.values(V.retention).every(v=>v===true));
 const anchors=[
 ["index/positive","have ePositive : 0 < s - 5 := by omega",loc.body],
 ["index/e-A-room","have eRoomA : s - 5 < L := by omega",loc.body],
 ["index/e-W-room","have eRoomW : s - 5 < W := by omega",loc.body],
 ["index/f-A-room","have fRoomA : s - 6 < L := by omega",loc.body],
 ["index/e-next","have eNext : s - 5 + 1 = s - 4 := by omega",loc.body],
 ["index/e-previous","have ePrevious : s - 5 - 1 = s - 6 := by omega",loc.body],
 ["index/f-next","have fNext : s - 6 + 1 = s - 5 := by omega",loc.body],
 ["index/reflected","have fReflected : L - 1 - (s - 6) = L - (s - 5) := by omega",loc.body],
 ["actual/R","have rCell := actual_ng_cell W r (s - 5) ar endR eRoomW",loc.body],
 ["actual/U","have uCell := actual_ng_cell W u (s - 5) au endU eRoomW",loc.body],
 ["actual/V","have vCell := actual_ng_cell W v (s - 5) av endV eRoomW",loc.body],
 ["actual/R-cuts","rw [mapR (s - 5) eRoomW, eNext, rLow, rBack] at rCell",loc.body],
 ["actual/U-cuts","rw [mapU (s - 5) eRoomW, eNext, uLow, uBack] at uCell",loc.body],
 ["actual/V-cuts","rw [mapV (s - 5) eRoomW, eNext, vLow, vBack] at vCell",loc.body],
 ["bound/V9","have vLower : 9 ≤ v (s - 5) := by omega",loc.body],
 ["bound/U9","have uNine : 9 ≤ u (s - 5) := by omega",loc.body],
 ["bound/U-back1","have uBackOne : carry u (W - (s - 5)) = 1 := by omega",loc.body],
 ["bound/U14","have uLower : 14 ≤ u (s - 5) := by omega",loc.body],
 ["bound/R17","have rLower : 17 ≤ r (s - 5) := by",loc.body],
 ["bound/R-range-split","by_cases small : r (s - 5) < 10",loc.body],
 ["actual/A-shift","have aEquation := actual_growing_eq L a (s - 5) aa endA ePositive eRoomA",loc.body],
 ["actual/A-rewrite","rw [mapA (s - 5) eRoomW, eNext, ePrevious] at aEquation",loc.body],
 ["actual/both-A-quotients","have aPrior := folded_carry_transition a L (s - 6) fRoomA aa.2.2.2.1",loc.body],
 ["actual/A-quotient-index","rw [fNext, fReflected] at aPrior",loc.body],
 ["actual/preceding-A-bound","have aBound := aa.2.2.1 (s - 6) fRoomA",loc.body],
 ["actual/preceding-A-bit","have fBit := aBits (s - 6) (by omega)",loc.body],
 ["modes/retained-existential","rcases profile.2.2 with",loc.body],
 ["modes/both-A-arms","rcases ten.2 with zero | nineMode",loc.body],
 ["exclusion/A0-upper","have smallR : r (s - 5) ≤ 10 := by",loc.body],
 ["exclusion/A0-true-equation","rw [aZero, nZero, eBackZero] at aEquation",loc.body],
 ["exclusion/A0-true-quotient","rw [eBackZero] at aPrior",loc.body],
 ["exclusion/A9-bit0","have nZero : carry a (s - 4) = 0 := by",loc.body],
 ["exclusion/A9-prior-lower","have priorLower : 9 ≤ a (s - 6) := by omega",loc.body],
 ["survivor/t3","have tThree : t = 3 := by omega",loc.body],
 ["survivor/A15","have nFifteen : a (s - 4) = 15 := by omega",loc.body],
 ["survivor/not-prior9","have priorNotNine : a (s - 6) ≠ 9 := by",loc.body],
 ["survivor/reflected0","have priorBackZero : carry a (L - (s - 6)) = 0 := by omega",loc.body],
 ["survivor/A7-or8","have priorSevenEight : a (s - 6) = 7 ∨ a (s - 6) = 8 := by omega",loc.body],
 ["survivor/correlation","have rFromPrior : r (s - 5) = 10 + a (s - 6) := by omega",loc.body],
 ["survivor/quotients-retained","aPrior.1, aPrior.2, aEquation",loc.body],
 ["endpoint/whole-old","refine ⟨retained, ?_⟩",end.body],
 ["endpoint/same-count","supplied.2 count positive bounded walk eighteen",end.body],
 ["endpoint/original-before","retained.2 k hk exited before i highExit",end.body],
 ["endpoint/typed-old-profile","KappaZeroCountOneSeventeenAPredecessorAt\n        L W P a r u v q h p g (i + 2 * count)",end.body],
 ["endpoint/seven-projections","exactEntry.2.1.1.1.1.1.1.1",end.body],
 ["endpoint/original-room","have lastA := incoming.1.1.2.2.1",end.body],
 ["endpoint/internal-nine","old.1.1.1 (by omega) room earlier qTen",end.body]
 ];
 for(const[id,needle,body]of anchors)ck("structure/"+id,body.includes(needle));
 const firstMap=loc.body.indexOf("have rCell := actual_ng_cell");
 for(const label of ["ePositive","eRoomA","eRoomW","fRoomA","eNext","ePrevious","fNext","fReflected"])
  ck("order/"+label+"-before-maps",loc.body.indexOf("have "+label)>=0&&loc.body.indexOf("have "+label)<firstMap);
 ck("order/A-room-before-growing",loc.body.indexOf("have ePositive")<loc.body.indexOf("have aEquation")&&loc.body.indexOf("have eRoomA")<loc.body.indexOf("have aEquation"));
 ck("order/f-room-before-quotient",loc.body.indexOf("have fRoomA")<loc.body.indexOf("have aPrior"));
 ck("source/no-new-phase-or-traversal",!/\b(?:FlatNineAt|OneTenPhaseAt|HighDirectFlatUVTenAt|Classical\.choose)\b/.test(loc.body));
 ck("source/one-parent-call",(end.body.match(/have retained := seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_r_excluded/g)||[]).length===1);
 ck("source/no-before-replacement",!/\b(?:choose|Classical\.choose)\b/.test(end.body)&&end.body.includes("supplied.1"));
 const required=[
 "9 ≤ v (s - 5)","14 ≤ u (s - 5)","17 ≤ r (s - 5)","r (s - 5) ≤ 18",
 "a (s - 5) = 9","a (s - 4) = 15","carry a (s - 5) = 0","carry a (s - 4) = 0",
 "carry a (L - (s - 5)) = 1","carry a (L - (s - 4)) = 1",
 "(a (s - 6) = 7 ∨ a (s - 6) = 8)","carry a (L - (s - 6)) = 0",
 "r (s - 5) = 10 + a (s - 6)","a (s - 3) = 3 + 9 * carry a (s - 2)",
 "a (s - 2) + 3 = 8 + 9 * carry a (s - 1)","a (s - 1) = 3 + 9 * carry a s",
 "a s + 3 = 4 + 9 * carry a (s + 1)","a (s + 1) = 7 + 9 * carry a (s + 2)",
 "carry a (s - 5) = (a (s - 6) + carry a (s - 6)) / 10",
 "carry a (L - (s - 6)) =\n    (a (s - 6) + carry a (L - (s - 5))) / 10"
 ];
 for(const[i,x]of required.entries())ck("public/correlation/"+i,pre.body.includes(x));
 ck("public/no-fixed-prior-alpha",!pre.body.includes("carry a (s - 6) = 0")&&!pre.body.includes("carry a (s - 6) = 1"));
 ck("supply/original17",eq(S.original17,oldEnd.args));
 ck("supply/same-source",eq(S.source,ids.SOURCE)&&eq(S.parent,ids.PARENT_SOURCE));
 ck("supply/no-added-room",S.room.new_caller_room===false);
 ck("supply/two-quotients",typeof S.actual_equations.prior_A_ordinary==="string"&&typeof S.actual_equations.prior_A_reflected==="string");
 ck("scope/proposal-history",N.status==="EXACT_SOURCE_CONTRACT_MAP_WITH_UNFORMALIZED_Q10_PROPOSAL"&&T.proposal_record===ids.PROPOSAL.git_blob);
 ck("scope/parent-pending-preserved",A.parent_peer_at_construction.status==="ROOT_SOURCE_PEER_PENDING_FOR694"&&T.parent.peer_at_construction==="ROOT_SOURCE_PEER_PENDING");
 ck("scope/36-topics",T.topics.length===36);
 for(const[label,record]of [["api",A],["inverse",V],["supply",S],["argument",T]])
  for(const key of ["native","host","provider","ref","enumeration"])
   ck("scope/"+label+"/"+key,has(record,"execution")&&has(record.execution,key)&&record.execution[key]===0);
 const failed=checks.filter(x=>!x.pass);
 return{
  schema:"p196.count_one_seventeen_ten.check_report.v1",status:"SOURCE_ONLY_UNCOMPILED",
  source:ids.SOURCE,public:ids.PUBLIC,full:ids.FULL,api:ids.API,
  input_count:Object.keys(M.inputs).length,contracts:{own:A.declarations.length,imported:A.used_contracts.length,total:all.length,owners:new Set(all.map(d=>d.owner)).size},
  audit_counts:counts,mathematical_topics:T.topics.length,source_structure_anchors:anchors.length,
  total:checks.length,passed:checks.length-failed.length,failures:failed,checks,
  execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}
 };
}
