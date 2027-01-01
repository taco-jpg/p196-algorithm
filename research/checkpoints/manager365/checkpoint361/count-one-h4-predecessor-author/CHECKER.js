function checkReversedPredecessor(I,M) {
 const {H,P}=Function(I.TOOLS)(), checks=[], ids={}, byOwner={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 const clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 for(const [role,id] of Object.entries(M.inputs)){
  ck("input/"+role+"/present",typeof I[role]==="string");
  if(typeof I[role]==="string"){
   ids[role]=H.ident(I[role]);byOwner[ids[role].git_blob]=I[role];
   ck("input/"+role+"/identity",eq(ids[role],id));
  }
 }
 const A=JSON.parse(I.API), B=JSON.parse(I.PARENT_API), G=JSON.parse(I.GENERATOR);
 const V=JSON.parse(I.INVERSE), S=JSON.parse(I.SUPPLY), T=JSON.parse(I.ARGUMENT), D=JSON.parse(I.OLDER_PEER);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenReversedPredecessor";
 const own=n=>A.declarations.find(d=>d.name===n);
 const pre=own("KappaZeroCountOneSeventeenReversedPredecessorAt");
 const loc=own("actual_count_one_seventeen_reversed_predecessor");
 const consumer=own("KappaZeroCountOneSeventeenReversedPredecessorConsumerAt");
 const data=own("SeventeenHighEighteenKappaZeroCountOneSeventeenReversedPredecessorData");
 const end=own("seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_predecessor");
 const pre2=own("KappaZeroCountOneSeventeenReversedNineAt");
 const loc2=own("actual_count_one_seventeen_reversed_nine");
 const consumer2=own("KappaZeroCountOneSeventeenReversedNineConsumerAt");
 const data2=own("SeventeenHighEighteenKappaZeroCountOneSeventeenReversedNineData");
 const end2=own("seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_nine");
 const oldData=B.declarations.find(d=>d.name==="SeventeenHighEighteenKappaZeroCountOneSeventeenHFourShapeData");
 const oldEnd=B.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_one_seventeen_h_four_shape");
 const all=[...A.declarations,...A.used_contracts], inherited=[...B.declarations,...B.used_contracts];
 ck("source/selected",ids.SOURCE.git_blob==="1dcf0dc878842c275db7472ac74da9195d0cf4c7");
 ck("source/first",ids.PARTIAL.git_blob==="bce98e99fbd5cd909aebf46fda7b4d02047170c8");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+ns]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+ns]));
 ck("source/imports",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),A.direct_imports)&&eq(A.direct_imports,["P196."+B.module]));
 ck("source/options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 ck("source/no-forbidden-token",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("api/counts",A.declarations.length===17&&A.used_contracts.length===278&&all.length===295);
 ck("api/all-inherited-literal",eq(A.used_contracts,inherited));
 ck("api/qualified-unique",new Set(all.map(d=>d.qualified)).size===all.length);
 ck("api/owners",new Set(all.map(d=>d.owner)).size===64);
 for(const d of all){
  const body=byOwner[d.owner];
  if(typeof body!=="string")throw Error("Missing owner "+d.owner);
  const actual=P.apiDecl(body,d.name,d.owner);
  actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const key of Object.keys(actual))ck("contract/"+d.qualified+"/"+key,eq(actual[key],d[key]));
 }
 ck("api/own-namespace",A.declarations.every(d=>d.namespace===ns&&d.qualified===ns+"."+d.name));
 ck("api/own-arity",eq(A.declarations.map(d=>d.arity),[6,6,8,7,7,12,11,12,16,14,12,17,12,17,14,12,17]));
 ck("api/local16",eq(loc.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","eight","room","profile"]));
 ck("api/local17",eq(loc2.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","nine","room","atZ","profile"]));
 ck("api/original17-initial",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args));
 ck("api/original17-appended",end2.binders===end.binders&&eq(end2.args,end.args));
 ck("api/whole-parent-first-initial",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/whole-parent-first-appended",norm(end2.type)===norm("("+end.type+") ∧ "+data2.name+" "+data2.args.join(" ")));
 ck("api/initial-profile-first",pre.body.startsWith("KappaZeroCountOneSeventeenHFourAt L W P a r u v q h p g s ∧"));
 ck("api/appended-profile-first",pre2.body.startsWith(pre.name+" L W P a r u v q h p g s ∧"));
 ck("api/initial-consumer-first",consumer.body.startsWith("KappaZeroCountOneSeventeenHFourShapeAt"));
 ck("api/appended-consumer-first",consumer2.body.startsWith(consumer.name));
 ck("api/Data-binders-initial",data.binders===oldData.binders);
 ck("api/Data-binders-appended",data2.binders===data.binders);
 ck("api/original17-parent-full-contract",eq(A.original17_parent.endpoint,oldEnd)&&eq(A.original17_parent.data,oldData));
 for(const d of A.source_first.declarations){
  const actual=P.apiDecl(I.PARTIAL,d.name,ids.PARTIAL.git_blob);
  actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const key of Object.keys(actual))ck("partial/"+d.name+"/"+key,eq(actual[key],d[key]));
  ck("partial/literal-selected/"+d.name,d.declaration===own(d.name).declaration);
 }
 ck("partial/count12",A.source_first.declarations.length===12);
 const queries=I.PARTIAL.split("\n").filter(x=>/^#print axioms\b/.test(x));
 ck("partial/query-count5",queries.length===5);
 for(const [i,line] of queries.entries())ck("partial/query-literal/"+i,I.SOURCE.split("\n").includes(line));
 ck("copy/count7",A.copied_private.length===7&&eq(A.copied_private.map(d=>d.name),A.declarations.slice(0,7).map(d=>d.name)));
 for(const d of A.copied_private){
  const owner=byOwner[d.owner],actual=P.apiDecl(owner,d.name,d.owner);
  actual.declaration=clean(actual.declaration);
  ck("copy/"+d.name+"/whole",actual.declaration===d.declaration&&d.declaration===own(d.name).declaration);
  ck("copy/"+d.name+"/identity",eq(H.ident(d.declaration),d.identity));
  ck("copy/"+d.name+"/span",owner.slice(d.source_span.offset_utf16,d.source_span.offset_utf16+d.source_span.length_utf16)===d.declaration);
 }
 const publicDecls=A.declarations.filter(d=>!d.header.startsWith("private "));
 function auditCounts(body){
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
 const counts={public:auditCounts(I.PUBLIC),full:auditCounts(I.FULL),parent:auditCounts(I.PARENT_FULL)};
 ck("audit/public-counts",eq(counts.public,{assertions:10,arguments:143,terminal:6,recursive:0,constructor:0,complete_bodies:6}));
 ck("audit/full-counts",eq(counts.full,{assertions:650,arguments:7270,terminal:374,recursive:5,constructor:1,complete_bodies:380}));
 ck("audit/parent-counts",eq(counts.parent,{assertions:640,arguments:7127,terminal:368,recursive:5,constructor:1,complete_bodies:374}));
 ck("audit/API-counts",eq(A.counts.public,counts.public)&&eq(A.counts.full,counts.full)&&eq(A.counts.parent,counts.parent));
 ck("audit/public-generator",G.public_prefix+G.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+G.public_suffix_queries.join("\n")+"\n"===I.PUBLIC);
 ck("audit/full-generator",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL&&eq(G.parent_full,ids.PARENT_FULL));
 ck("audit/public-order",publicDecls.length===10&&G.public_examples.length===10);
 for(const [i,d]of publicDecls.entries()){
  ck("audit/own-contract/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));
  ck("audit/own-query/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified&&I.SOURCE.includes("#print axioms "+d.qualified));
 }
 const fb=P.assertionBlocks(I.FULL),pb=P.assertionBlocks(I.PARENT_FULL),ob=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<pb.length;i++)ck("audit/parent-literal/"+i,fb[i]===pb[i]);
 for(let i=0;i<ob.length;i++)ck("audit/appended-literal/"+i,fb[pb.length+i]===ob[i]);
 for(const role of ["PUBLIC","FULL"]){
  const body=I[role],first=body.indexOf(P.publicExample(pre)),opened=body.indexOf("open "+ns+"\n");
  ck("audit/own-namespace-before/"+role,opened>=0&&first>opened);
  ck("audit/valid-namespace-commands/"+role,body.split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 ck("audit/inherited-selective-opens",eq(I.FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x)),I.PARENT_FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x))));
 function replay(body,spans){
  for(const s of [...spans].sort((a,b)=>b.offset-a.offset)){
   if(body.slice(s.offset,s.offset+s.before.length)!==s.before)throw Error("Span mismatch");
   body=body.slice(0,s.offset)+s.after+body.slice(s.offset+s.before.length);
  }return body;
 }
 for(const [id,x,before,after]of [
  ["initial-Data",V.initial_Data_adapter,oldData.declaration,data.declaration],
  ["initial-header",V.initial_endpoint_header_adapter,oldEnd.header,end.header],
  ["appended-Data",V.appended_Data_adapter,data.declaration,data2.declaration],
  ["appended-header",V.appended_endpoint_header_adapter,end.header,end2.header]
 ]){
  ck("inverse/"+id+"/before",eq(x.before,H.ident(before)));
  ck("inverse/"+id+"/after",eq(x.after,H.ident(after)));
  ck("inverse/"+id+"/forward",replay(before,x.spans)===after);
  ck("inverse/"+id+"/reverse",replay(after,x.reverse_spans)===before);
  ck("inverse/"+id+"/two-spans",x.spans.length===2&&x.reverse_spans.length===2);
 }
 ck("inverse/extension-before",eq(V.source_extension.before,ids.PARTIAL));
 ck("inverse/extension-after",eq(V.source_extension.after,ids.SOURCE));
 ck("inverse/extension-forward",replay(I.PARTIAL,V.source_extension.spans)===I.SOURCE);
 ck("inverse/extension-reverse",replay(I.SOURCE,V.source_extension.reverse_spans)===I.PARTIAL);
 ck("inverse/extension-single-span",V.source_extension.spans.length===1&&V.source_extension.reverse_spans.length===1);
 ck("inverse/extension-before-end",V.source_extension.spans[0].offset===I.PARTIAL.indexOf("end "+ns));
 for(const d of V.source_extension.retained_declarations){
  ck("inverse/literal-declaration/"+d.name,own(d.name).declaration===d.declaration&&eq(H.ident(d.declaration),d.identity));
 }
 ck("inverse/empty-to-source",eq(V.source_creation.before,H.ident(""))&&eq(V.source_creation.after,ids.SOURCE)&&replay("",[V.source_creation.forward])===I.SOURCE&&replay(I.SOURCE,[V.source_creation.inverse])==="");
 const anchors=[
  ["initial/whole-profile","refine ⟨profile, ?_⟩",loc.body],
  ["initial/actual-F-back","have aFBack : carry a (L - (s - 6)) = 0",loc.body],
  ["initial/full-Q-cell","have qFWhole := actual_growing_cell W q (s - 6)",loc.body],
  ["initial/Q-bound","have hUpper : h (s - 6) ≤ 11 := by omega",loc.body],
  ["initial/H-nine","have hNineF : h (s - 6) = 9",loc.body],
  ["initial/Q8-or17","have qZModes : q (s - 7) = 8 ∨ q (s - 7) = 17",loc.body],
  ["initial/current-HP","have currentHP :",loc.body],
  ["initial/full-F-record","have stateF : H4NineAt W P q h p g u v (s - 6) 1 9 9 1 0 0 1",loc.body],
  ["initial/R-cell","have rZ := actual_ng_cell W r (s - 7)",loc.body],
  ["initial/U-cell","have uZ := actual_ng_cell W u (s - 7)",loc.body],
  ["initial/V-cell","have vZ := actual_ng_cell W v (s - 7)",loc.body],
  ["initial/A-cell","have aZ := actual_growing_cell L a (s - 7)",loc.body],
  ["initial/A-both-quotients","have aYQuot := folded_carry_transition a L (s - 8)",loc.body],
  ["initial/A9-before-match","have notNine : a (s - 8) ≠ 9",loc.body],
  ["initial/actual-off-nine","have matched := quotient_pair_off_nine (a (s - 8))",loc.body],
  ["initial/whole-TrueUV","have trueZ := actual_true_uv W u v q (s - 7)",loc.body],
  ["initial-end/whole-parent","refine ⟨retained, ?_⟩",end.body],
  ["initial-end/same-count","supplied.2 count positive bounded walk eighteen",end.body],
  ["initial-end/exact-guard","intro qOne cZero",end.body],
  ["initial-end/actual-A-room","have lastA := incoming.1.1.2.2.1",end.body],
  ["initial-end/no-width-premise","have room := lastA.2.1",end.body],
  ["appended/whole-initial","refine ⟨profile, ?_⟩",loc2.body],
  ["appended/genuine-G9","have gNineZ : g (s - 7) = 9 := atZ.1.1.1",loc2.body],
  ["appended/all-three-HP","(h (s - 7) = 12 ∧ p (s - 7) = 4)",loc2.body],
  ["appended/full-Q-cell","have qZWhole := actual_growing_cell W q (s - 7)",loc2.body],
  ["appended/actual-Q-quotients","have qYQuot := folded_carry_transition q W (s - 8)",loc2.body],
  ["appended/actual-A-map","have aY := actual_growing_cell L a (s - 8)",loc2.body],
  ["appended/actual-W-quotients","have aWQuot := folded_carry_transition a L (s - 9)",loc2.body],
  ["appended/R14-bound","have ceiling : r (s - 8) ≤ 14 := by omega",loc2.body],
  ["appended/R15-bound","have ceiling : r (s - 8) ≤ 15 := by omega",loc2.body],
  ["appended/H9-Q1-or10","have qCases : q (s - 8) = 1 ∨ q (s - 8) = 10",loc2.body],
  ["appended/H12-Q4-or13","have qCases : q (s - 8) = 4 ∨ q (s - 8) = 13",loc2.body],
  ["appended/H14-Q6-or15","have qCases : q (s - 8) = 6 ∨ q (s - 8) = 15",loc2.body],
  ["appended/full-H4","have stateZ : H4NineAt W P q h p g u v (s - 7) 8 9 9 1 0 0 1",loc2.body],
  ["appended/genuine-reversed","have reversedZ : ReversedHNineAt W P q h p g u v (s - 7)",loc2.body],
  ["appended/whole-earlier-UV","have trueY := actual_true_uv W u v q (s - 8)",loc2.body],
  ["appended/both-R-modes","rcases rModes with normal | exceptional",loc2.body],
  ["appended/R9-off-nine","have notNine : a (s - 9) ≠ 9",loc2.body],
  ["appended/R14-retained","have rFourteen := exceptional.1",loc2.body],
  ["appended-end/whole-initial","refine ⟨retained, ?_⟩",end2.body],
  ["appended-end/original-system","have system := old.1.1.1",end2.body],
  ["appended-end/initial-h-prefix","have initial : h 0 = 3 ∧ h 1 = 4 ∧ h 2 = 9",end2.body],
  ["appended-end/defining-carry","simp only [carry, initial.1, initial.2.1, initial.2.2]",end2.body],
  ["appended-end/i8-derived","have eight : 8 ≤ i := by",end2.body],
  ["appended-end/actual-before","have atZ := before (i - 8) (by omega)",end2.body],
  ["appended-end/same-index","have beforeZ : 3 + (i - 8) = i + 2 * count - 7",end2.body],
  ["appended-end/same-room","have room := lastA.2.1",end2.body],
  ["predicate/full-stateZ","H4NineAt W P q h p g u v (s - 7) 8 9 9 1 0 0 1",pre2.body],
  ["predicate/full-reversed","ReversedHNineAt W P q h p g u v (s - 7)",pre2.body],
  ["predicate/actual-U-cuts","carry u (s - 8) = 1 ∧ carry u (W - (s - 8)) = 1",pre2.body],
  ["predicate/actual-V-cuts","carry v (s - 8) = 0 ∧ carry v (W - (s - 8)) = 0",pre2.body],
  ["predicate/R9-current1","carry r (s - 8) = 1 ∧",pre2.body],
  ["predicate/R9-reflected0","r (s - 8) = 9 ∧ carry r (W - (s - 8)) = 0",pre2.body],
  ["predicate/R14-reflected1","r (s - 8) = 14 ∧ carry r (W - (s - 8)) = 1",pre2.body],
  ["predicate/actual-A9-exception","a (s - 8) = 4 ∧ a (s - 9) = 9",pre2.body],
  ["predicate/conditional-Q1-c0","q (s - 4) = 1 → carry r (s - 5) = 0 →",consumer2.body],
  ["predicate/original-count-bound","count ≤ 2",data2.body]
 ];
 for(const[id,fragment,body]of anchors)ck("structure/"+id,body.includes(fragment));
 ck("structure/i8-before-query",end2.body.indexOf("have eight :")<end2.body.indexOf("have atZ := before"));
 ck("structure/full-HP-before-Q-join",loc2.body.indexOf("have hpModes :")<loc2.body.indexOf("have reduced :"));
 ck("structure/normal-exception-both",pre2.body.includes("((r (s - 8) = 9")&&pre2.body.includes("(r (s - 8) = 14"));
 ck("structure/no-new-traversal",!/h_four_departure_transport\b|reversed_h_to_existing_exit\b/.test(P.scanLean(I.SOURCE)));
 ck("structure/no-flat-cast",!/\bFlatNineAt\b/.test(pre2.body)&&!/\bEarlierQOneActualPorts\b/.test(loc2.body));
 const flat=A.used_contracts.find(d=>d.name==="FlatNineAt"),oldPorts=A.used_contracts.find(d=>d.name==="EarlierQOneActualPorts"),reversed=A.used_contracts.find(d=>d.name==="ReversedHNineAt");
 ck("boundary/flat-owner",flat.owner==="d1e621f8e26468967dd04bb106a89d064264395f");
 ck("boundary/flat-required-cuts",flat.body.includes("carry h (i + 1) = 0")&&flat.body.includes("carry h (P - (i + 1)) = 1"));
 ck("boundary/reversed-required-cuts",reversed.body.includes("carry h (i + 1) = 1")&&reversed.body.includes("carry h (P - (i + 1)) = 0"));
 ck("boundary/older-R9-cuts",oldPorts.owner==="7756e8942009f3180c6a12086880ef664666848a"&&oldPorts.body.includes("r w = 9 ∧ carry r w = 0 ∧ carry r (W - w) = 1"));
 ck("supply/source",eq(S.selected_source,ids.SOURCE)&&eq(S.source_first,ids.PARTIAL)&&eq(S.parent_source,ids.PARENT_SOURCE));
 ck("supply/local-inputs",eq(S.initial_local_inputs,loc.args)&&eq(S.appended_local_inputs,loc2.args));
 ck("supply/original17",S.original17.binders===end.binders&&S.original17.new_caller_inputs===0&&S.original17.initial_parent_first===true&&S.original17.appended_initial_result_first===true);
 ck("supply/all-HP-modes",eq(S.full_H_P_inversion.retained_before_join,["H9/P9","H12/P4","H14/P9"]));
 ck("supply/no-band-premise",S.internal_before_supply.no_extra_band===true);
 ck("supply/interface-mismatches",S.exact_interface_boundaries.FlatNineAt.matching===false&&S.exact_interface_boundaries.EarlierQOneActualPorts_R9.matching===false&&S.exact_interface_boundaries.EarlierQOneActualPorts_R14.matching===false);
 ck("supply/no-recurrence-or-traversal",S.exact_interface_boundaries.recurrence_claim===false&&S.exact_interface_boundaries.new_traversal_or_exit===false);
 ck("argument/source",eq(T.source,ids.SOURCE)&&eq(T.source_first,ids.PARTIAL));
 ck("argument/topics42",T.topics.length===42&&T.topics.every(t=>t.status==="SOURCE_INSPECTED_UNCOMPILED"));
 ck("argument/contribution",eq(T.contribution,S.contribution)&&typeof S.contribution.root==="string"&&typeof S.contribution.agent390==="string");
 ck("dependency/later-2bbae-source-peer",D.peer.decision.git_blob==="b1fb5de8ace7229a9213e90acaa95a2f98667e65"&&D.peer_counts.passed===5079&&D.peer_counts.total===5079);
 ck("dependency/binding",eq(S.dependency_closure,ids.OLDER_PEER)&&eq(D.selected_source,ids.SOURCE));
 ck("dependency/7e-pending-preserved",A.parent_peer_at_construction==="7e665_ROOT_REVIEW_NOT_YET_BOUND"&&S.parent_peer_at_construction===A.parent_peer_at_construction);
 for(const[label,record]of [["api",A],["inverse",V],["supply",S],["argument",T],["older_peer",D]]){
  for(const key of ["native","lean","host","provider","ref","enumeration"])
   ck("scope/"+label+"/"+key,has(record,"execution")&&has(record.execution,key)&&record.execution[key]===0);
 }
 const failed=checks.filter(c=>!c.pass);
 return{
  schema:"p196.count_one_seventeen_reversed_predecessor.check_report.v1",status:"SOURCE_ONLY_UNCOMPILED",
  source:ids.SOURCE,source_first:ids.PARTIAL,public:ids.PUBLIC,full:ids.FULL,api:ids.API,
  input_count:Object.keys(M.inputs).length,
  contracts:{own:A.declarations.length,imported:A.used_contracts.length,total:all.length,owners:new Set(all.map(d=>d.owner)).size},
  audit_counts:counts,mathematical_topics:T.topics.length,source_structure_anchors:anchors.length,
  total:checks.length,passed:checks.length-failed.length,failures:failed,checks,
  execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}
 };
}
