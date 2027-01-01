function checkHFourShape(I,M) {
 const {H,P}=Function(I.TOOLS)(),checks=[],ids={},byOwner={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 const clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 for(const [role,id]of Object.entries(M.inputs)){
  ck("input/"+role+"/present",typeof I[role]==="string");
  if(typeof I[role]==="string"){ids[role]=H.ident(I[role]);byOwner[ids[role].git_blob]=I[role];ck("input/"+role+"/identity",eq(ids[role],id));}
 }
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenHFourShape";
 const own=n=>A.declarations.find(d=>d.name===n);
 const helper=own("existing_high_walk_count_one"),pred=own("KappaZeroCountOneSeventeenHFourShapeAt"),local=own("actual_count_one_seventeen_h_four_shape"),data=own("SeventeenHighEighteenKappaZeroCountOneSeventeenHFourShapeData"),end=own("seventeen_high_eighteen_kappa_zero_count_one_seventeen_h_four_shape");
 const oldData=B.declarations.find(d=>d.name==="SeventeenHighEighteenKappaZeroCountOneSeventeenHFourData"),oldEnd=B.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_one_seventeen_h_four");
 const all=[...A.declarations,...A.used_contracts],inherited=[...B.declarations,...B.used_contracts];
 ck("source/selected",ids.SOURCE.git_blob==="7e665685207edeeb7fa060b19b4173b0ed1f4046");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+ns]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+ns]));
 ck("source/imports",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196."+B.module]));
 ck("source/options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 ck("source/no-forbidden-token",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("api/counts",A.declarations.length===5&&A.used_contracts.length===273&&all.length===278);
 ck("api/all-inherited-literal",eq(A.used_contracts,inherited));
 ck("api/all-qualified-unique",new Set(all.map(d=>d.qualified)).size===all.length);
 for(const d of all){
  const body=byOwner[d.owner];if(typeof body!=="string")throw Error("Missing owner "+d.owner);
  const actual=P.apiDecl(body,d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const key of Object.keys(actual))ck("contract/"+d.qualified+"/"+key,eq(actual[key],d[key]));
 }
 ck("api/own-namespace",A.declarations.every(d=>d.namespace===ns&&d.qualified===ns+"."+d.name));
 ck("api/own-arity",eq(A.declarations.map(d=>d.arity),[14,14,20,12,17]));
 ck("api/local20",eq(local.args,["L","W","P","a","r","u","v","q","h","p","g","i","s","j","seven","sameDeparture","sameExit","eighteen","highExit","profile"]));
 ck("api/original17",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args));
 ck("api/whole-parent-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/profile-first",pred.body.startsWith("KappaZeroCountOneSeventeenHFourConsumerAt L W P a r u v q h p g s j ∧"));
 ck("api/full-original-high-exit",pred.body.includes("HighDirectFlatExitData W P q h p g u v i j ∧"));
 ck("api/no-additional-original-guard",data.binders===oldData.binders);
 const names=[pred,local,data,end];
 const auditCounts=function auditCounts(body){
 let args=0,terminal=0,recursive=0,constructor=0;
 const blocks=P.assertionBlocks(body);
 for(const b of blocks){
  const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;
  let depth=0,at=-1;
  for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))depth++;else if(")]}".includes(t[j]))depth--;else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}}
  if(at<0)throw Error("assertion boundary");
  const proof=t.slice(at+2).trim();
  if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
  else if(/\brfl\b/.test(proof))recursive++;
  else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
 }
 return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
};
 const counts={public:auditCounts(I.PUBLIC),full:auditCounts(I.FULL),parent:auditCounts(I.PARENT_FULL)};
 ck("audit/public-counts",eq(counts.public,{assertions:4,arguments:63,terminal:2,recursive:0,constructor:0,complete_bodies:2}));
 ck("audit/full-counts",eq(counts.full,{assertions:640,arguments:7127,terminal:368,recursive:5,constructor:1,complete_bodies:374}));
 ck("audit/parent-counts",eq(counts.parent,{assertions:636,arguments:7064,terminal:366,recursive:5,constructor:1,complete_bodies:372}));
 ck("audit/public-generator",G.public_prefix+G.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+G.public_suffix_queries.join("\n")+"\n"===I.PUBLIC);
 ck("audit/full-generator",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL&&eq(G.parent_full,ids.PARENT_FULL));
 for(const[i,d]of names.entries()){
  ck("audit/own-full/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));
  ck("audit/own-query/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified&&I.SOURCE.includes("#print axioms "+d.qualified));
 }
 const fb=P.assertionBlocks(I.FULL),pb=P.assertionBlocks(I.PARENT_FULL),ob=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<pb.length;i++)ck("audit/parent-literal/"+i,fb[i]===pb[i]);
 for(let i=0;i<ob.length;i++)ck("audit/appended/"+i,fb[pb.length+i]===ob[i]);
 for(const role of ["PUBLIC","FULL"]){
  const body=I[role],first=body.indexOf(P.publicExample(pred)),opened=body.indexOf("open "+ns+"\n");
  ck("audit/namespace-before-own/"+role,opened>=0&&first>opened);
  ck("audit/namespace-valid/"+role,body.split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 ck("audit/selective-opens-literal",eq(I.FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x)),I.PARENT_FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x))));
 function replay(body,spans){
  for(const s of [...spans].sort((a,b)=>b.offset-a.offset)){if(body.slice(s.offset,s.offset+s.before.length)!==s.before)throw Error("Span mismatch");body=body.slice(0,s.offset)+s.after+body.slice(s.offset+s.before.length);}
  return body;
 }
 for(const[id,x,before,after]of [
  ["Data",V.parent_Data_adapter,oldData.declaration,data.declaration],
  ["header",V.parent_endpoint_header_adapter,oldEnd.header,end.header]
 ]){
  ck("inverse/"+id+"/before",eq(x.before,H.ident(before)));
  ck("inverse/"+id+"/after",eq(x.after,H.ident(after)));
  ck("inverse/"+id+"/forward",replay(before,x.spans)===after);
  ck("inverse/"+id+"/reverse",replay(after,x.reverse_spans)===before);
  ck("inverse/"+id+"/two-spans",x.spans.length===2&&x.reverse_spans.length===2);
 }
 ck("inverse/empty-to-source",eq(V.source_creation.before,H.ident(""))&&eq(V.source_creation.after,ids.SOURCE)&&replay("",[V.source_creation.forward])===I.SOURCE&&replay(I.SOURCE,[V.source_creation.inverse])==="");
 ck("inverse/retained-parent",eq(V.parent,ids.PARENT_SOURCE)&&V.retained_parent.binders_literal===oldEnd.binders&&V.retained_parent.endpoint_first_conjunct===oldEnd.type&&V.retained_parent.assertions_literal===636);
 const structures=[
  ["helper/positive-count","by_cases one : count = 1",helper.body],
  ["helper/legal-selected-second","have second := walk 1 (by omega)",helper.body],
  ["helper/full-ten-start","have ten := second.1.2.2.2.1",helper.body],
  ["helper/actual-Q18","(eighteen : q (i + 2) = 18)",helper.header],
  ["local/whole-profile-first","refine ⟨profile, highExit, sameDeparture, by omega, ?_, ?_⟩",local.body],
  ["local/actual-selected-walk","intro selectedCount positive walk",local.body],
  ["local/existing-H4-record","have supplied := (profile.2 qOne).2 cZero",local.body],
  ["local/no-constructor","have transport := supplied.2",local.body],
  ["local/same-physical-record","have physical := profile.1.2 qOne",local.body],
  ["local/H4-from-actual-c0","have hFour : h (s - 4) = 4 := by",local.body],
  ["local/first-index","have firstIndex : s - 5 + 1 = i - 2 := by omega",local.body],
  ["local/middle-index","have secondIndex : s - 5 + 2 = i - 1 := by omega",local.body],
  ["local/actual-current-index","have currentIndex : s - 4 = i - 2 := by omega",local.body],
  ["local/actual-Q17-index","have middleIndex : s - 3 = i - 1 := by omega",local.body],
  ["local/Q17-field","have suppliedSeventeen := profile.1.1.1.2.2.2",local.body],
  ["local/existing-disjunction","rcases transport.2.2 with stopped | direct | longer",local.body],
  ["local/immediate-low-index","have tooEarly := stopped.1",local.body],
  ["local/direct-whole-records","exact ⟨direct.2.1, direct.2.2.2.1, seventeen, direct.2.2.2.2⟩",local.body],
  ["local/long-arm-actual-H7","have sevenNext : h (s - 5 + 1) = 7 := longer.2.1.2.2.1",local.body],
  ["local/shared-H-index","rw [currentIndex] at hFour",local.body],
  ["endpoint/same-parent-call","have retained := seventeen_high_eighteen_kappa_zero_count_one_seventeen_h_four",end.body],
  ["endpoint/whole-parent-first","refine ⟨retained, ?_⟩",end.body],
  ["endpoint/same-selected-count","supplied.2 count positive bounded walk eighteen",end.body],
  ["endpoint/same-count-one","have exactEntry := known.2.2 countOne",end.body],
  ["endpoint/same-original-room-index","exactEntry.1 (by omega) sameExit eighteen highExit exactEntry.2",end.body],
  ["predicate/old-record-first","KappaZeroCountOneSeventeenHFourConsumerAt L W P a r u v q h p g s j",pred.body],
  ["predicate/original-exit-retained","HighDirectFlatExitData W P q h p g u v i j",pred.body],
  ["predicate/actual-indices","s = i + 2 ∧ j = i + 3",pred.body],
  ["predicate/all-existing-positive-counts","∀ selectedCount, 0 < selectedCount →",pred.body],
  ["predicate/guards-retained","q (s - 4) = 1 → carry r (s - 5) = 0 →",pred.body],
  ["predicate/full-first-H4","H4NineAt W P q h p g u v (i - 2) 1 4 9 0 1 0 1",pred.body],
  ["predicate/full-middle-H4","H4NineAt W P q h p g u v (i - 1) 8 9 9 0 1 0 1",pred.body],
  ["predicate/Q17-flat-middle","q (i - 1) = 17 ∧ FlatNineAt P h p g (i - 1)",pred.body]
 ];
 for(const[id,fragment,body]of structures)ck("structure/"+id,body.includes(fragment));
 ck("structure/transport-constructor-zero",!/h_four_departure_transport\b/.test(P.scanLean(I.SOURCE)));
 ck("structure/new-existence-zero",!/\b(?:obtain|choose)\b/.test(local.body+helper.body)&&!pred.body.includes("∃"));
 ck("structure/no-new-physical-classifier",!A.declarations.some(d=>["Cell","GCell","actual_ng_cell","actual_growing_cell"].includes(d.name)));
 const h4=A.used_contracts.find(d=>d.name==="H4TransportData");
 ck("supplier/H4-owner",h4.owner==="25df7df2652131d6b4f979d4968b2e728a221375");
 ck("supplier/H4-three-arms",h4.body.includes("j = s + 1 ∧ H4LowAt")&&h4.body.includes("(s + 1) 1 4 9 0 1 0 1")&&h4.body.includes("(s + 1) 4 7 14 0 0 1 1"));
 const walk=A.used_contracts.find(d=>d.name==="HighDirectFlatWalk"),step=A.used_contracts.find(d=>d.name==="HighDirectFlatTwoStepData"),ten=A.used_contracts.find(d=>d.name==="HighDirectFlatUVTenAt");
 ck("supplier/walk-whole-step",walk.body==="∀ t, t < count →\n    HighDirectFlatTwoStepData W P q h p g u v (i + 2 * t) j");
 ck("supplier/step-ten-first",step.body.startsWith("HighDirectFlatUVTenAt W P q h p g u v i ∧"));
 ck("supplier/ten-Q10-field",ten.body.startsWith("FlatNineAt P h p g i ∧ GrowingCoupledNineAt W P q h p g i ∧\n  H4CellsAt W P q h p g u v i ∧\n  q i = 10"));
 const ancestor=A.used_contracts.find(d=>d.name==="KappaZeroCountOneEightExcludedAt"),one=A.used_contracts.find(d=>d.name==="KappaZeroCountOneSeventeenOneAt"),AP=A.used_contracts.find(d=>d.name==="KappaZeroCountOneSeventeenAPredecessorAt");
 ck("supplier/Q17-exact-field",ancestor.body.endsWith("q (s - 3) = 17"));
 ck("supplier/first-conjunct-chain",one.body.startsWith("KappaZeroCountOneSeventeenAPredecessorAt")&&AP.body.startsWith("KappaZeroCountOneEightExcludedAt"));
 ck("supply/source",eq(S.selected_source,ids.SOURCE));
 ck("supply/parent",eq(S.parent_source,ids.PARENT_SOURCE));
 ck("supply/local-input-list",eq(S.local_inputs,local.args));
 ck("supply/six-internal-records",S.local_input_supply.length===6&&eq(S.local_input_supply.map(x=>x.name),local.args.slice(-6)));
 ck("supply/no-new-constructor",S.selected_H4_shape.constructor_calls===0&&S.selected_H4_shape.no_new_exit_or_traversal===true);
 ck("supply/no-selected-count-replacement",S.actual_high_count.selected_count_not_replaced===true);
 ck("supply/remaining-four-groups",S.unchanged_alternatives.length===4);
 ck("argument/source",eq(T.source,ids.SOURCE));
 ck("argument/26-topics",T.topics.length===26&&T.topics.every(x=>x.status==="SOURCE_INSPECTED_UNCOMPILED"));
 ck("parent/pending-at-construction",A.parent_peer_at_construction==="2bbae_ROOT_INDEPENDENT_REVIEW_PENDING"&&S.parent_peer_at_construction===A.parent_peer_at_construction);
 for(const[label,record]of [["api",A],["inverse",V],["supply",S],["argument",T]])for(const key of ["native","lean","host","provider","ref","enumeration"])ck("scope/"+label+"/"+key,has(record,"execution")&&has(record.execution,key)&&record.execution[key]===0);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"p196.count_one_seventeen_h_four_shape.check_report.v1",status:"SOURCE_ONLY_UNCOMPILED",source:ids.SOURCE,public:ids.PUBLIC,full:ids.FULL,api:ids.API,input_count:Object.keys(M.inputs).length,contracts:{own:A.declarations.length,imported:A.used_contracts.length,total:all.length,owners:new Set(all.map(d=>d.owner)).size},audit_counts:counts,mathematical_topics:T.topics.length,source_structure_checks:structures.length+3,total:checks.length,passed:checks.length-failed.length,failures:failed,checks,execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}
