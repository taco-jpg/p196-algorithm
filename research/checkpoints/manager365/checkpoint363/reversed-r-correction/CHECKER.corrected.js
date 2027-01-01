function checkReversedR(I,M) {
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
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),F=JSON.parse(I.FIRST_API);
 const G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),D=JSON.parse(I.LATER_BINDING);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenReversedRRestriction";
 const own=n=>A.declarations.find(d=>d.name===n);
 const pre=own("KappaZeroCountOneSeventeenReversedRAt"),loc=own("actual_count_one_seventeen_reversed_r");
 const con=own("KappaZeroCountOneSeventeenReversedRConsumerAt"),data=own("SeventeenHighEighteenKappaZeroCountOneSeventeenReversedRData"),end=own("seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_r");
 const no=own("actual_count_one_seventeen_reversed_r_impossible"),con2=own("KappaZeroCountOneSeventeenReversedRExcludedAt"),data2=own("SeventeenHighEighteenKappaZeroCountOneSeventeenReversedRExcludedData"),end2=own("seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_r_excluded");
 const oldData=B.declarations.find(d=>d.name==="SeventeenHighEighteenKappaZeroCountOneSeventeenReversedNineData"),oldEnd=B.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_one_seventeen_reversed_nine");
 const all=[...A.declarations,...A.used_contracts],inherited=[...B.declarations,...B.used_contracts];
 ck("source/selected",ids.SOURCE.git_blob==="694cfb3349da2a765ac3c9c097c9402926296428");
 ck("source/first",ids.FIRST_SOURCE.git_blob==="267fb38a60a70ec7adc3cc05dfa272b482d3caed");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+ns]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+ns]));
 ck("source/imports",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196."+B.module])&&eq(A.direct_imports,["P196."+B.module]));
 ck("source/options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 ck("source/forbidden",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("api/counts",A.declarations.length===15&&A.used_contracts.length===295&&all.length===310);
 ck("api/owners65",new Set(all.map(d=>d.owner)).size===65);
 ck("api/inherited-literal",eq(A.used_contracts,inherited));
 ck("api/unique-qualified",new Set(all.map(d=>d.qualified)).size===all.length);
 for(const d of all){
  const body=byOwner[d.owner];if(typeof body!=="string")throw Error("Missing owner "+d.owner);
  const actual=P.apiDecl(body,d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const k of Object.keys(actual))ck("contract/"+d.qualified+"/"+k,eq(actual[k],d[k]));
 }
 ck("api/own-namespace",A.declarations.every(d=>d.namespace===ns&&d.qualified===ns+"."+d.name));
 ck("api/own-arities",eq(A.declarations.map(d=>d.arity),[6,6,8,7,7,12,12,17,14,12,17,16,14,12,17]));
 ck("api/restriction17",eq(loc.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","eleven","room","atY","profile"]));
 ck("api/exclusion16",eq(no.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","eleven","room","profile"]));
 ck("api/original17-initial",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args));
 ck("api/original17-final",end2.binders===end.binders&&eq(end2.args,end.args));
 ck("api/whole-parent-first-initial",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/whole-first-stage-first",norm(end2.type)===norm("("+end.type+") ∧ "+data2.name+" "+data2.args.join(" ")));
 ck("api/profile-first",pre.body.startsWith("KappaZeroCountOneSeventeenReversedNineAt L W P a r u v q h p g s ∧"));
 ck("api/consumer-first",con.body.startsWith("KappaZeroCountOneSeventeenReversedNineConsumerAt"));
 ck("api/excluded-consumer-first",con2.body.startsWith(con.name));
 ck("api/Data-binders-retained",data.binders===oldData.binders&&data2.binders===data.binders);
 ck("api/final-conditional-false",con2.body.endsWith("(q (s - 4) = 1 → carry r (s - 5) = 0 → False)"));
 ck("api/final-local-False",no.type==="False");
 ck("source-first/eleven",F.declarations.length===11&&A.source_first.declarations.length===11);
 ck("source-first/API-literal",eq(A.source_first.declarations,F.declarations));
 for(const d of F.declarations){
  const actual=P.apiDecl(I.FIRST_SOURCE,d.name,ids.FIRST_SOURCE.git_blob);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const k of Object.keys(actual))ck("first-contract/"+d.name+"/"+k,eq(actual[k],d[k]));
  ck("first-contract/literal-selected/"+d.name,d.declaration===own(d.name).declaration);
 }
 const firstQueries=I.FIRST_SOURCE.split("\n").filter(x=>/^#print axioms\b/.test(x));
 ck("source-first/five-queries",firstQueries.length===5);
 for(const[i,q]of firstQueries.entries())ck("source-first/query-retained/"+i,I.SOURCE.split("\n").includes(q));
 ck("copy/six",A.copied_private.length===6&&eq(A.copied_private.map(d=>d.name),A.declarations.slice(0,6).map(d=>d.name)));
 for(const d of A.copied_private){
  const body=byOwner[d.owner],actual=P.apiDecl(body,d.name,d.owner);
  ck("copy/"+d.name+"/whole",clean(actual.declaration)===d.declaration&&own(d.name).declaration===d.declaration);
  ck("copy/"+d.name+"/identity",eq(H.ident(d.declaration),d.identity));
  ck("copy/"+d.name+"/exact-span",body.slice(d.source_span.offset_utf16,d.source_span.offset_utf16+d.source_span.length_utf16)===d.declaration);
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

 const counts={public:auditCounts(I.PUBLIC,P),full:auditCounts(I.FULL,P),parent:auditCounts(I.PARENT_FULL,P),source_first_full:auditCounts(I.FIRST_FULL,P)};
 ck("audit/public-counts",eq(counts.public,{assertions:9,arguments:131,terminal:5,recursive:0,constructor:0,complete_bodies:5}));
 ck("audit/full-counts",eq(counts.full,{assertions:659,arguments:7401,terminal:379,recursive:5,constructor:1,complete_bodies:385}));
 ck("audit/parent-counts",eq(counts.parent,{assertions:650,arguments:7270,terminal:374,recursive:5,constructor:1,complete_bodies:380}));
 ck("audit/first-counts",eq(counts.source_first_full,{assertions:655,arguments:7342,terminal:377,recursive:5,constructor:1,complete_bodies:383}));
 for(const k of Object.keys(counts))ck("audit/API-counts/"+k,eq(counts[k],A.counts[k]));
 ck("audit/PUBLIC.autoImplicit_false",/^set_option autoImplicit false$/m.test(I.PUBLIC));
 ck("audit/PUBLIC.Elab_async_false",/^set_option Elab\.async false$/m.test(I.PUBLIC));
 ck("audit/generator.autoImplicit_false",/^set_option autoImplicit false$/m.test(G.public_prefix));
 ck("audit/generator.Elab_async_false",/^set_option Elab\.async false$/m.test(G.public_prefix));
 ck("audit/selected-public-binding",eq(A.public,ids.PUBLIC));
 ck("audit/selected-generator-binding",eq(A.generator,ids.GENERATOR));
 ck("history/source-first-public-omission-preserved",!/^set_option autoImplicit false$/m.test(I.FIRST_PUBLIC)&&!/^set_option Elab\.async false$/m.test(I.FIRST_PUBLIC));
 ck("audit/public-generator",G.public_prefix+G.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+G.public_suffix_queries.join("\n")+"\n"===I.PUBLIC);
 ck("audit/full-generator",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL&&eq(G.parent_full,ids.PARENT_FULL));
 const pubs=A.declarations.filter(d=>!d.header.startsWith("private "));
 ck("audit/nine-public",pubs.length===9&&G.public_examples.length===9);
 for(const[i,d]of pubs.entries()){
  ck("audit/complete-own/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));
  ck("audit/query/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified&&I.SOURCE.includes("#print axioms "+d.qualified));
 }
 const fb=P.assertionBlocks(I.FULL),pb=P.assertionBlocks(I.PARENT_FULL),ob=P.assertionBlocks(I.PUBLIC),ib=P.assertionBlocks(I.FIRST_FULL);
 for(let i=0;i<pb.length;i++)ck("audit/parent-literal/"+i,fb[i]===pb[i]);
 for(let i=0;i<ib.length;i++)ck("audit/source-first-literal/"+i,fb[i]===ib[i]);
 for(let i=0;i<ob.length;i++)ck("audit/own-appended/"+i,fb[pb.length+i]===ob[i]);
 for(const role of ["PUBLIC","FULL"]){
  const body=I[role],first=body.indexOf(P.publicExample(pre)),opened=body.indexOf("open "+ns+"\n");
  ck("audit/namespace-before/"+role,opened>=0&&first>opened);
  ck("audit/namespace-commands/"+role,body.split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 ck("audit/selective-opens-retained",eq(I.FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x)),I.PARENT_FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x))));
 const firstGenerator=JSON.parse(I.FIRST_GENERATOR);
 ck("audit/source-first-public-generator",firstGenerator.public_prefix+firstGenerator.public_examples.map(x=>x.text).join("\n\n")+"\n\n"+firstGenerator.public_suffix_queries.join("\n")+"\n"===I.FIRST_PUBLIC);
 ck("audit/source-first-full-generator",firstGenerator.full_prefix+I.PARENT_FULL+firstGenerator.full_suffix===I.FIRST_FULL);
 function replay(body,spans){
  for(const s of [...spans].sort((a,b)=>b.offset-a.offset)){
   if(body.slice(s.offset,s.offset+s.before.length)!==s.before)throw Error("Span mismatch");
   body=body.slice(0,s.offset)+s.after+body.slice(s.offset+s.before.length);
  }return body;
 }
 for(const[id,x,before,after]of [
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
 ck("inverse/extension-before",eq(V.source_extension.before,ids.FIRST_SOURCE));
 ck("inverse/extension-after",eq(V.source_extension.after,ids.SOURCE));
 ck("inverse/extension-forward",replay(I.FIRST_SOURCE,V.source_extension.spans)===I.SOURCE);
 ck("inverse/extension-reverse",replay(I.SOURCE,V.source_extension.reverse_spans)===I.FIRST_SOURCE);
 ck("inverse/one-additive-insertion",V.source_extension.spans.length===1&&V.source_extension.reverse_spans.length===1&&V.source_extension.spans[0].before==="");
 ck("inverse/insertion-before-end",V.source_extension.spans[0].offset===I.FIRST_SOURCE.indexOf("end "+ns));
 for(const d of V.source_extension.retained_declarations)ck("inverse/literal-first/"+d.name,own(d.name).declaration===d.declaration&&eq(H.ident(d.declaration),d.identity));
 ck("inverse/empty-to-source",eq(V.source_creation.before,H.ident(""))&&eq(V.source_creation.after,ids.SOURCE)&&replay("",[V.source_creation.forward])===I.SOURCE&&replay(I.SOURCE,[V.source_creation.inverse])==="");
 ck("inverse/source-first-artifacts",eq(V.initial_artifacts.source,ids.FIRST_SOURCE)&&eq(V.initial_artifacts.api,ids.FIRST_API)&&eq(V.initial_artifacts.public,ids.FIRST_PUBLIC)&&eq(V.initial_artifacts.full,ids.FIRST_FULL)&&eq(V.initial_artifacts.generator,ids.FIRST_GENERATOR));
 const anchors=[
  ["restriction/whole-prior","refine ⟨profile, ?_⟩",loc.body],
  ["restriction/current-H-P","have currentHP :",loc.body],
  ["restriction/actual-state-cells","have hZ := cellsZ.2.2.2.2.1",loc.body],
  ["restriction/true-Q-grow","have qYWhole := actual_growing_cell W q (s - 8)",loc.body],
  ["restriction/true-Q-reflected","rw [yNext, yPrevious, qOneY, qBackZZero] at qY",loc.body],
  ["restriction/Q-both-quotients","have qWQuot := folded_carry_transition q W (s - 9)",loc.body],
  ["restriction/H-bound","have hUpper : h (s - 8) ≤ 11 := by omega",loc.body],
  ["restriction/supplied-G9","have gNineY : g (s - 8) = 9 := atY.1.1.1",loc.body],
  ["restriction/genuine-H-P","have hpNine : h (s - 8) = 9 ∧ p (s - 8) = 9",loc.body],
  ["restriction/both-Q-modes","have qWModes : q (s - 9) = 8 ∨ q (s - 9) = 17",loc.body],
  ["restriction/actual-U-cell","have uW := actual_ng_cell W u (s - 9)",loc.body],
  ["restriction/actual-V-cell","have vW := actual_ng_cell W v (s - 9)",loc.body],
  ["restriction/actual-R-cell","have rWWhole := actual_ng_cell W r (s - 9)",loc.body],
  ["restriction/correlated-U11","q (s - 9) = 8 ∧ u (s - 9) = 11",loc.body],
  ["restriction/correlated-U13","q (s - 9) = 17 ∧ u (s - 9) = 13",loc.body],
  ["restriction/actual-A-growing","have aW := actual_growing_cell L a (s - 9)",loc.body],
  ["restriction/A-prior-quotients","have aVQuot := folded_carry_transition a L (s - 10)",loc.body],
  ["restriction/both-R-modes","rcases rModes with normal | exceptional",loc.body],
  ["restriction/R9-upper15","have ceiling : r (s - 9) ≤ 15 := by omega",loc.body],
  ["restriction/R14-upper9","have ceiling : r (s - 9) ≤ 9 := by omega",loc.body],
  ["restriction/full-H4","have stateY : H4NineAt W P q h p g u v (s - 8) 1 9 9 1 0 0 1",loc.body],
  ["restriction/genuine-reversed","have reversedY : ReversedHNineAt W P q h p g u v (s - 8)",loc.body],
  ["restriction/full-UV-prior","have trueW := actual_true_uv W u v q (s - 9)",loc.body],
  ["endpoint/whole-parent","refine ⟨retained, ?_⟩",end.body],
  ["endpoint/same-count","supplied.2 count positive bounded walk eighteen",end.body],
  ["endpoint/old-system","have system := old.1.1.1",end.body],
  ["endpoint/initial-h-prefix","have initial : h 0 = 3 ∧ h 1 = 4 ∧ h 2 = 9",end.body],
  ["endpoint/actual-current-H","have hCurrentZ : carry h (i + 2 * count - 7) = 1",end.body],
  ["endpoint/internal-i9","have nine : 9 ≤ i := by",end.body],
  ["endpoint/original-before","have atY := before (i - 9) (by omega)",end.body],
  ["endpoint/actual-before-index","have beforeY : 3 + (i - 9) = i + 2 * count - 8",end.body],
  ["endpoint/incoming-room","have lastA := incoming.1.1.2.2.1",end.body],
  ["exclusion/positive-source","(eleven : 11 ≤ s)",no.header],
  ["exclusion/next-index","have vNext : s - 10 + 1 = s - 9 := by omega",no.body],
  ["exclusion/previous-index","have vPrevious : s - 10 - 1 = s - 11 := by omega",no.body],
  ["exclusion/t-next-index","have tNext : s - 11 + 1 = s - 10 := by omega",no.body],
  ["exclusion/positive-before-map","have aV := actual_growing_cell L a (s - 10) aa endA (by omega) (by omega)",no.body],
  ["exclusion/genuine-A9-cuts","aNineV, aLowW, aLowV, aBackV] at aV",no.body],
  ["exclusion/true-quotient","have aTQuot := folded_carry_transition a L (s - 11)",no.body],
  ["exclusion/reflected-index","have aTBackIndex : L - 1 - (s - 11) = L - (s - 10)",no.body],
  ["exclusion/actual-reflected-zero","rw [tNext, aTBackIndex, aBackV] at aTQuot",no.body],
  ["exclusion/R-small","have rSmall : r (s - 10) ≤ 9 := by omega",no.body],
  ["exclusion/same-R-cell","have rV := actual_ng_cell W r (s - 10)",no.body],
  ["exclusion/R-next-cuts","rw [vNext, mapR (s - 10) (by omega), rLowW, rBackW] at rV",no.body],
  ["exclusion/U-zero","have uZero : u (s - 10) = 0 := by omega",no.body],
  ["exclusion/same-U-cell","have uV := actual_ng_cell W u (s - 10)",no.body],
  ["exclusion/U-real-outlet","rw [vNext, uLowW] at uV",no.body],
  ["final-endpoint/whole-first-stage","refine ⟨retained, ?_⟩",end2.body],
  ["final-endpoint/same-original-count","supplied.2 count positive bounded walk eighteen",end2.body],
  ["final-endpoint/conditional-only","intro qOne cZero",end2.body],
  ["final-endpoint/same-prior","have reduced := exactEntry.2.2 qOne cZero",end2.body],
  ["final-endpoint/actual-room","have room := lastA.2.1",end2.body],
  ["final-endpoint/same-system-bound","old.1.1.1 (by omega) room reduced.2",end2.body],
  ["predicate/current-R-mode","r (s - 8) = 9 ∧ carry r (W - (s - 8)) = 0",pre.body],
  ["predicate/actual-A5-A9","a (s - 9) = 5 ∧ a (s - 10) = 9",pre.body],
  ["predicate/actual-R-outlets","carry r (s - 9) = 1 ∧ carry r (W - (s - 9)) = 1",pre.body],
  ["predicate/actual-U-outlet","carry u (s - 9) = 1",pre.body],
  ["predicate/complete-parent-count","count ≤ 2",data2.body]
 ];
 for(const[id,fragment,body]of anchors)ck("structure/"+id,body.includes(fragment));
 ck("structure/derived-i9-before-query",end.body.indexOf("have nine :")<end.body.indexOf("have atY := before"));
 ck("structure/v-positive-index-before-map",no.body.indexOf("have vPrevious :")<no.body.indexOf("have aV := actual_growing_cell"));
 ck("structure/reflection-before-quotient-use",no.body.indexOf("have aTBackIndex :")<no.body.indexOf("rw [tNext, aTBackIndex, aBackV]"));
 ck("structure/no-flat-cast",!/\bFlatNineAt\b/.test(pre.body+loc.body+no.body));
 ck("structure/no-old-intake-cast",!/\bEarlierQOneActualPorts\b/.test(loc.body+no.body));
 ck("structure/no-new-traversal",!/h_four_departure_transport\b|reversed_h_to_existing_exit\b|one_ten_to_existing_exit\b/.test(P.scanLean(I.SOURCE)));

 const grow=own("actual_growing_cell"),ng=own("actual_ng_cell");
 ck("supplier/grow-positive-guard",grow.header.includes("(positive : 0 < i)")&&grow.header.includes("(room : i < L)"));
 ck("supplier/grow-shifted-outer",grow.type.includes("(carry a (L - (i - 1)))"));
 ck("supplier/ng-exact-cuts",ng.type.includes("(carry a (L - i))")&&ng.type.includes("(carry a (L - (i + 1)))"));
 const flat=A.used_contracts.find(d=>d.name==="FlatNineAt"),ports=A.used_contracts.find(d=>d.name==="EarlierQOneActualPorts");
 ck("supplier/flat-mismatch",flat.body.includes("carry h (i + 1) = 0")&&pre.body.includes("(s - 8) 1 9 9 1 0 0 1"));
 ck("supplier/old-R-mismatch",ports.body.includes("r w = 9 ∧ carry r w = 0 ∧ carry r (W - w) = 1")&&pre.body.includes("r (s - 8) = 9")&&loc.header.includes("KappaZeroCountOneSeventeenReversedNineAt"));
 ck("supply/source",eq(S.selected_source,ids.SOURCE)&&eq(S.source_first,ids.FIRST_SOURCE)&&eq(S.parent_source,ids.PARENT_SOURCE));
 ck("supply/original17",S.original17.binders===end2.binders&&S.original17.new_caller_inputs===0&&S.original17.initial_parent_first===true&&S.original17.appended_initial_result_first===true);
 ck("supply/local-inputs",eq(S.local_inputs.restriction,loc.args)&&eq(S.local_inputs.exclusion,no.args));
 ck("supply/no-added-before",S.before_supply.no_new_band_premise===true&&S.final_joint_exclusion.no_new_before_query===true);
 ck("supply/no-added-room",S.room_supply.new_room_or_age_premise===false);
 ck("supply/no-free-cut-or-traversal",S.final_joint_exclusion.no_free_cut===true&&S.final_joint_exclusion.no_new_traversal===true);
 ck("supply/retained-seven-groups",S.retained.length===7);
 ck("argument/selected",eq(T.source,ids.SOURCE)&&eq(T.source_first,ids.FIRST_SOURCE)&&eq(T.parent,ids.PARENT_SOURCE));
 ck("argument/35-topics",T.topics.length===35&&T.topics.every(x=>x.status==="SOURCE_INSPECTED_UNCOMPILED"));
 ck("argument/contribution",eq(T.contribution,S.contribution)&&typeof T.contribution.root==="string"&&typeof T.contribution.agent390==="string");
 ck("dependency/later7e",D.peer.decision.git_blob==="ccbf86301346f7b439955dbbb1284dcdd0cc6c1d"&&D.counts.passed===1123&&D.counts.total===1123);
 ck("dependency/exact-binding",eq(S.later_7e_binding,ids.LATER_BINDING)&&eq(D.applies_to.selected_source,ids.SOURCE)&&eq(D.applies_to.prior_source,ids.PARENT_SOURCE));
 ck("dependency/pending-preserved",A.parent_peer_at_construction==="1dcf_ROOT_INDEPENDENT_REVIEW_PENDING"&&S.parent_peer_at_construction===A.parent_peer_at_construction);
 for(const[label,record]of [["api",A],["inverse",V],["supply",S],["argument",T],["later_binding",D]]){
  for(const key of ["native","lean","host","provider","ref","enumeration"])
   ck("scope/"+label+"/"+key,has(record,"execution")&&has(record.execution,key)&&record.execution[key]===0);
 }
 const failed=checks.filter(x=>!x.pass);
 return{
  schema:"p196.count_one_seventeen_reversed_r.check_report.v1",status:"SOURCE_ONLY_UNCOMPILED",
  source:ids.SOURCE,source_first:ids.FIRST_SOURCE,public:ids.PUBLIC,full:ids.FULL,api:ids.API,
  input_count:Object.keys(M.inputs).length,contracts:{own:A.declarations.length,imported:A.used_contracts.length,total:all.length,owners:new Set(all.map(d=>d.owner)).size},
  audit_counts:counts,mathematical_topics:T.topics.length,source_structure_anchors:anchors.length,
  total:checks.length,passed:checks.length-failed.length,failures:failed,checks,
  execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}
 };
}
