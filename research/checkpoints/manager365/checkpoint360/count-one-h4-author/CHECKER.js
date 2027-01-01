function checkHFour(I,M) {
 const {H,P}=Function(I.TOOLS)(),checks=[],ids={},byOwner={};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 const clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 for(const [role,id]of Object.entries(M.inputs)){ck("input/"+role+"/present",typeof I[role]==="string");if(typeof I[role]==="string"){ids[role]=H.ident(I[role]);byOwner[ids[role].git_blob]=I[role];ck("input/"+role+"/identity",eq(ids[role],id));}}
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),C=JSON.parse(I.ARITY_CORRECTION),O=JSON.parse(I.ARITY_OBSERVER);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenHFourConsumer";
 const own=n=>A.declarations.find(x=>x.name===n);
 const pred=own("KappaZeroCountOneSeventeenHFourAt"),local=own("actual_count_one_seventeen_h_four"),at=own("KappaZeroCountOneSeventeenHFourConsumerAt"),data=own("SeventeenHighEighteenKappaZeroCountOneSeventeenHFourData"),end=own("seventeen_high_eighteen_kappa_zero_count_one_seventeen_h_four");
 const oldData=B.declarations.find(x=>x.name==="SeventeenHighEighteenKappaZeroCountOneSeventeenOneData"),oldEnd=B.declarations.find(x=>x.name==="seventeen_high_eighteen_kappa_zero_count_one_seventeen_one");
 const all=[...A.declarations,...A.used_contracts],inherited=[...B.declarations,...B.core_declarations,...B.used_contracts];
 ck("source/selected",ids.SOURCE.git_blob==="2bbae6b027de44f1cb3f1876d4c122e21642cb6a");
 ck("source/partial",ids.PARTIAL_SOURCE.git_blob==="6c88482adf4c7f14b7aa4627b6e0e2e35c7c3d51");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+ns]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+ns]));
 ck("source/imports",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196."+B.module,"P196.Direct196Nongrowth.TwoEntryReversedHFourTransport"]));
 ck("source/options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 ck("source/no-unsupported-proof-token",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("api/counts",A.declarations.length===12&&A.used_contracts.length===261&&all.length===273);
 ck("api/whole-inherited-contracts",eq(A.used_contracts.slice(0,inherited.length),inherited));
 ck("api/two-added-contracts",A.additional_contracts.length===2&&eq(A.used_contracts.slice(inherited.length).map(d=>({qualified:d.qualified,owner:d.owner})),A.additional_contracts));
 ck("api/all-qualified-unique",new Set(all.map(x=>x.qualified)).size===all.length);
 for(const d of all){const b=byOwner[d.owner];if(typeof b!=="string")throw Error("Missing source owner "+d.owner);const actual=P.apiDecl(b,d.name,d.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);for(const key of Object.keys(actual))ck("contract/"+d.qualified+"/"+key,eq(actual[key],d[key]));}
 ck("api/own-qualified",A.declarations.every(d=>d.namespace===ns&&d.qualified===ns+"."+d.name));
 ck("api/public-arguments",eq([pred.arity,local.arity,at.arity,data.arity,end.arity],[12,18,13,12,17]));
 ck("api/local18",eq(local.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","eight","room","atF","profile","cZero"]));
 ck("api/original17",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args));
 ck("api/whole-parent-type-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/six-private-copies",A.copied_private.length===6);
 for(const cp of A.copied_private){const d=P.apiDecl(byOwner[cp.owner],cp.name,cp.owner);ck("copy/"+cp.name,own(cp.name).declaration===cp.declaration&&clean(d.declaration)===cp.declaration&&cp.declaration.startsWith("private "));}
 ck("api/eight-partial-declarations",A.retained_partial_declarations.length===8);
 for(const d of A.retained_partial_declarations){const p=P.apiDecl(I.PARTIAL_SOURCE,d.name,ids.PARTIAL_SOURCE.git_blob);ck("partial/"+d.name,clean(p.declaration)===d.declaration&&own(d.name).declaration===d.declaration&&eq(H.ident(d.declaration),d.identity));}
 const h4=A.used_contracts.find(d=>d.name==="h_four_departure_transport");
 ck("supplier/H4-actual23",h4.owner==="25df7df2652131d6b4f979d4968b2e728a221375"&&h4.arity===23&&eq(h4.args,["W","P","q","h","p","g","u","v","s","j","ctx","hu","hv","cu","cv","uv","vq","limit","room","departure","four","exited","before"]));
 const mismatch=A.used_contracts.find(d=>d.name==="EarlierQOneActualPorts");
 ck("supplier/Q12-mismatch-retained",mismatch.owner==="7756e8942009f3180c6a12086880ef664666848a"&&mismatch.body.includes("r w = 9 ∧ carry r w = 0 ∧ carry r (W - w) = 1")&&A.consumer_mismatch.no_cast===true);
 const carry=A.primitive_carry;
 ck("carry/owner",carry.declared_namespace==="DecimalDigits"&&carry.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("carry/body",byOwner[carry.source.git_blob].slice(carry.offset_utf16,carry.end_utf16)===carry.body&&eq(H.ident(carry.body),carry.identity));
 function auditCounts(body){
  let args=0,terminal=0,recursive=0,constructor=0;const blocks=P.assertionBlocks(body);
  for(const b of blocks){const t=P.scanLean(b);args+=P.binderArgs(t.slice(7,P.topColon(t))).length;let depth=0,at=-1;
   for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))depth++;else if(")]}".includes(t[j]))depth--;else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}}
   if(at<0)throw Error("assertion assignment boundary");const proof=t.slice(at+2).trim();
   if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
   else if(/\brfl\b/.test(proof))recursive++;
   else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
  }return{assertions:blocks.length,arguments:args,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
 }
 const counts={public:auditCounts(I.PUBLIC),full:auditCounts(I.FULL),parent:auditCounts(I.PARENT_FULL)};
 ck("audit/public-counts",eq(counts.public,{assertions:5,arguments:72,terminal:3,recursive:0,constructor:0,complete_bodies:3}));
 ck("audit/full-counts",eq(counts.full,{assertions:636,arguments:7064,terminal:366,recursive:5,constructor:1,complete_bodies:372}));
 ck("audit/parent-counts",eq(counts.parent,{assertions:631,arguments:6992,terminal:363,recursive:5,constructor:1,complete_bodies:369}));
 ck("audit/public-generator",G.public_prefix+G.public_examples.map((x,i)=>x.text+"\n\n"+G.public_suffix_queries[i]).join("\n\n")+"\n"===I.PUBLIC);
 ck("audit/full-generator",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL&&eq(G.parent_full,ids.PARENT_FULL));
 const ps=[pred,local,at,data,end];
 for(const [i,d]of ps.entries()){ck("audit/own-full-contract/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));ck("audit/own-query/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified&&I.SOURCE.includes("#print axioms "+d.qualified));}
 const fb=P.assertionBlocks(I.FULL),pb=P.assertionBlocks(I.PARENT_FULL),ob=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<pb.length;i++)ck("audit/parent-literal/"+i,fb[i]===pb[i]);
 for(let i=0;i<ob.length;i++)ck("audit/appended/"+i,fb[pb.length+i]===ob[i]);
 const exactH4=pb.filter(x=>x.includes(h4.qualified));
 ck("audit/H4-inherited-full-assertion",exactH4.length===1&&exactH4[0]===P.publicExample(h4));
 for(const role of ["PUBLIC","FULL"]){const s=I[role],first=s.indexOf(P.publicExample(pred)),op=s.indexOf("open "+ns+"\n");ck("audit/namespace-before-own/"+role,op>=0&&first>op);ck("audit/valid-namespace-lines/"+role,s.split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));}
 ck("audit/selective-opens-preserved",eq(I.FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x)),I.PARENT_FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x))));
 function replay(s,spans,rev=false){for(const e of rev?[...spans].reverse():spans){const a=rev?e.after:e.before,b=rev?e.before:e.after;if(s.slice(e.offset,e.offset+a.length)!==a)throw Error("inverse mismatch");s=s.slice(0,e.offset)+b+s.slice(e.offset+a.length);}return s;}
 const pairs=[["partial",V.partial_extension,I.PARTIAL_SOURCE,I.SOURCE],["Data",V.parent_Data_adapter,oldData.declaration,data.declaration],["header",V.parent_endpoint_header_adapter,oldEnd.header,end.header]];
 for(const [id,x,a,b]of pairs){ck("inverse/"+id+"/before",eq(x.before,H.ident(a)));ck("inverse/"+id+"/after",eq(x.after,H.ident(b)));ck("inverse/"+id+"/forward",replay(a,x.spans)===b);ck("inverse/"+id+"/reverse",replay(b,x.spans,true)===a);}
 ck("inverse/site-counts",eq(pairs.map(x=>x[1].spans.length),[3,2,2]));
 ck("inverse/new-module",eq(V.new_module.before,H.ident(""))&&eq(V.new_module.after,ids.SOURCE)&&V.new_module.forward.offset===0&&V.new_module.forward.delete===""&&V.new_module.forward.insert===I.SOURCE&&V.new_module.inverse.offset===0&&V.new_module.inverse.delete===I.SOURCE&&V.new_module.inverse.insert==="");
 ck("inverse/ref-zero",has(V,"verified_tree_mutations")&&V.verified_tree_mutations===0);
 const st=[
 ["whole-profile-first",local.body.startsWith("by\n  refine ⟨profile, ?_⟩")],
 ["same-e-G9",local.body.includes("have atE := old.1.2.1")&&local.body.includes("have gE : g (s - 5) = 9 := atE.1.1.1")],
 ["same-f-G9",local.body.includes("have gF : g (s - 6) = 9 := atF.1.1.1")],
 ["actual-c-cut",local.binders.includes("(cZero : carry r (s - 5) = 0)")],
 ["same-parent-A-cut",local.body.includes("rcases old.2.2 with")&&local.body.includes("exact oneMode.2.2.2.2.1")],
 ["e-next-index",local.body.includes("s - 5 + 1 = s - 4 := by omega")],
 ["e-previous-index",local.body.includes("s - 5 - 1 = s - 6 := by omega")],
 ["f-next-index",local.body.includes("s - 6 + 1 = s - 5 := by omega")],
 ["f-previous-index",local.body.includes("s - 6 - 1 = s - 7 := by omega")],
 ["z-next-index",local.body.includes("s - 7 + 1 = s - 6 := by omega")],
 ["actual-e-H",local.body.includes("actual_ng_cell P h (s - 5) ah endH")&&local.body.includes("hNLow, hNBackZero")],
 ["actual-e-P",local.body.includes("actual_ng_cell P p (s - 5) ap endP")&&local.body.includes("gE, pNLow, pNBack")],
 ["full-e-HP-alternatives",local.body.includes("have hpE :")&&local.body.includes("h (s - 5) = 2 ∧ p (s - 5) = 4")&&local.body.includes("h (s - 5) = 4 ∧ p (s - 5) = 9")],
 ["actual-n-Q-inner-bit",local.body.includes("qBits (W - (s - 3))")&&local.body.includes("have qNBackZero : carry q (W - (s - 4)) = 0 := by omega")],
 ["actual-e-Q-growing",local.body.includes("actual_growing_cell W q (s - 5) aq endQ")&&local.body.includes("eNext, ePrevious, mapQ (s - 5)")],
 ["actual-e-Q-beta",local.body.includes("carry q (W - (s - 5)) = carry q (s - 4) := by")],
 ["actual-f-Q-pair",local.body.includes("have qFLow := qFQuot.1")&&local.body.includes("have qFBack := qFQuot.2")],
 ["q9-mode-correlated-b1",norm(local.body).includes("q (s - 6) = 9 ∧ carry q (s - 4) = 1 ∧ h (s - 5) = 2")],
 ["actual-f-A-growing",local.body.includes("actual_growing_cell L a (s - 6) aa endA")&&norm(local.body).includes("aFValue, aFBack, aEOrdinary")],
 ["both-z-A-quotients",local.body.includes("have aZLow := aZQuot.1")&&local.body.includes("have aZBack := aZQuot.2")],
 ["true-z-A-bounds",local.body.includes("aa.2.2.1 (s - 7)")&&local.body.includes("aBits (s - 7)")],
 ["shared-R-lower",local.body.includes("have rFLower : 5 + carry q (s - 4) ≤ r (s - 6) := by omega")],
 ["actual-f-U",local.body.includes("actual_ng_cell W u (s - 6) au endU")],
 ["actual-f-V",local.body.includes("actual_ng_cell W v (s - 6) av endV")],
 ["actual-f-R-cuts",local.body.includes("actual_ng_cell W r (s - 6) ar endR")&&local.body.includes("cZero, rEBack")],
 ["actual-b-case",local.body.includes("by_cases zero : carry q (s - 4) = 0")],
 ["surviving-q12",local.body.includes("have qTwelveE : q (s - 5) = 12 := by omega")],
 ["surviving-q1",local.body.includes("have qOneF : q (s - 6) = 1 := by")],
 ["actual-R9-exception",local.body.includes("r (s - 6) = 9 ∧ carry r (s - 6) = 0 ∧ carry r (W - (s - 6)) = 1")],
 ["actual-prior-A",local.body.includes("a (s - 7) = 3 + 9 * carry a (s - 6)")&&local.body.includes("carry a (L - (s - 7)) = carry a (s - 6)")],
 ["actual-f-Q-outer-pair",local.body.includes("have qZLow := qZQuot.1")&&local.body.includes("have qZBack := qZQuot.2")],
 ["H11-before-HP",local.body.indexOf("have hFUpper : h (s - 6) ≤ 11")<local.body.indexOf("have hF := actual_ng_cell")],
 ["actual-f-H/P",local.body.includes("actual_ng_cell P h (s - 6) ah endH")&&local.body.includes("actual_ng_cell P p (s - 6) ap endP")],
 ["complete-trueUV-at-both",local.body.includes("actual_true_uv W u v q (s - 6)")&&local.body.includes("actual_true_uv W u v q (s - 5)")],
 ["full-reversed-H",local.body.includes("have reversedF : ReversedHNineAt W P q h p g u v (s - 6)")],
 ["full-H4-departure",local.body.includes("have departureE : ReversedHDepartureAt W P q h p g u v (s - 5)")],
 ["UV-helper-two-actual-maps",own("actual_true_uv").body.includes("rw [mapU i room] at uCell")&&own("actual_true_uv").body.includes("rw [mapV i room] at vCell")&&own("actual_true_uv").body.includes("refine ⟨uCell, vCell, ?_⟩")],
 ["raw-parent-once",end.body.split("have retained := seventeen_high_eighteen_kappa_zero_count_one_seventeen_one").length===2],
 ["raw-parent-first",end.body.includes("refine ⟨retained, ?_⟩")],
 ["raw-same-count",end.body.includes("supplied.2 count positive bounded walk eighteen")],
 ["raw-five-guards",end.body.includes("profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero")],
 ["raw-same-exact-entry",end.body.includes("have exactEntry := known.2.2 countOne")&&end.body.includes("refine ⟨exactEntry.1, exactEntry.2, ?_⟩")],
 ["raw-same-Q1-physical",end.body.includes("have physical := exactEntry.2.2 qOne")],
 ["raw-intrinsic-i7",end.body.includes("have seven := exactEntry.1")],
 ["raw-original-before-i7",end.body.includes("have atF := before (i - 7) (by omega)")&&end.body.includes("3 + (i - 7) = i + 2 * count - 6")],
 ["raw-original-A-room",end.body.includes("have lastA := incoming.1.1.2.2.1")&&end.body.includes("have room := lastA.2.1")],
 ["raw-local-once",end.body.split("exact actual_count_one_seventeen_h_four").length===2],
 ["raw-no-Q3-conditional",end.body.includes("have notThree : q (i + 2 * count - 5) ≠ 3")&&end.body.includes("have twelve := converted.2.2.1")],
 ["raw-center-bound",norm(end.body).includes("supplied_exit_center_bound W P q h p g k context.1 (by omega) before")],
 ["raw-local-before",end.body.includes("have suppliedT := before (t - 3) (by omega)")&&end.body.includes("3 + (t - 3) = t := by omega")],
 ["raw-H4-once",end.body.split("h_four_departure_transport").length===2],
 ["raw-H4-same-j",norm(end.body).includes("(i + 2 * count - 5) (3 + k) context au av endU endV mapU mapV")&&norm(end.body).includes("departure four exited fromE).2")],
 ["no-Q12-cast",!end.body.includes("earlier_q_one_not_after_twelve")&&!local.body.includes("EarlierQOneActualPorts")],
 ["no-RH-count-constructor",!end.body.includes("reversed_h_to_existing_exit")],
 ["same-count2-guards",data.body.includes("count ≤ 2")&&data.body.includes("count = 1 → 7 ≤ i")]
 ];
 for(const [id,p]of st)ck("source-structure/"+id,p);
 const clauses=["carry q (s - 4) = 1","q (s - 5) = 12","q (s - 6) = 1","r (s - 6) = 9","carry r (s - 6) = 0","carry r (W - (s - 6)) = 1","u (s - 6) = 9","v (s - 6) = 0","carry u (s - 6) = 1","carry v (s - 6) = 1","carry u (W - (s - 6)) = 1","carry v (W - (s - 6)) = 0","a (s - 6) = 6","a (s - 7) = 3 + 9 * carry a (s - 6)","carry a (L - (s - 7)) = carry a (s - 6)","ReversedHNineAt W P q h p g u v (s - 6)","ReversedHDepartureAt W P q h p g u v (s - 5)","h (s - 5) = 4"];
 for(const [i,c]of clauses.entries())ck("result/full-correlated-clause/"+i,norm(pred.body).includes(norm(c)));
 ck("result/predicate-parent-first",norm(pred.body).startsWith("KappaZeroCountOneSeventeenOnePhysicalAt L W P a r u v q h p g s ∧"));
 ck("result/raw-At-parent-first",norm(at.body).startsWith("KappaZeroCountOneSeventeenOneAt L W P a r u v q h p g s ∧"));
 ck("result/Q1-c0-implications",norm(at.body).includes("q (s - 4) = 1 → q (s - 5) ≠ 3 ∧ (carry r (s - 5) = 0 →")&&norm(at.body).includes("H4TransportData W P q h p g u v (s - 5) j"));
 ck("supply/17",S.original_inputs.arity===17&&S.original_inputs.header===end.header&&eq(S.original_inputs.args,end.args));
 ck("supply/local18",S.local_actual_interface.arity===18&&S.local_actual_interface.header===local.header&&eq(S.local_actual_interface.args,local.args));
 ck("supply/no-new-original-input",has(S,"new_original_caller_inputs")&&S.new_original_caller_inputs===0);
 ck("supply/24bindings",S.bindings.length===24&&S.shared_equations.length===7);
 for(const[k,v]of Object.entries(S.preserved))ck("supply/preserved/"+k,v===true);
 for(const[k,v]of Object.entries(S.new_assumptions))ck("supply/no-new/"+k,v===false);
 ck("supply/actual23",S.bindings.find(x=>x[0]==="same_H4_exit")[1].includes("exact23-input"));
 ck("arity/history-failure-preserved",O.comparison.recorded===22&&O.comparison.expected===23&&O.comparison.pass===false);
 ck("arity/source-unchanged",eq(C.source_unchanged,ids.SOURCE)&&eq(C.api_unchanged,ids.API)&&eq(C.public_unchanged,ids.PUBLIC)&&eq(C.full_unchanged,ids.FULL));
 ck("arity/one-span-forward",replay(I.SUPPLY_ORIGINAL,[C.span])===I.SUPPLY);
 ck("arity/one-span-reverse",replay(I.SUPPLY,[C.span],true)===I.SUPPLY_ORIGINAL);
 ck("arity/identities",eq(C.original,ids.SUPPLY_ORIGINAL)&&eq(C.selected,ids.SUPPLY)&&eq(C.observer,ids.ARITY_OBSERVER));
 ck("argument/topics36",T.topic_count===36&&T.topics.length===36&&T.topics.every(x=>x.length===2));
 ck("argument/equations",eq(T.shared_equations,S.shared_equations));
 ck("argument/remaining",eq(T.remaining,S.remaining)&&T.remaining.length===3);
 ck("qualification/parent-pending-preserved",A.parent_status_at_construction==="82e4_SOURCE_ONLY_UNCOMPILED_ROOT_PEER_PENDING");
 for(const role of ["API","INVERSE","SUPPLY","ARGUMENT"]){const x=JSON.parse(I[role]);for(const k of ["native","lean","host","provider","ref","enumeration"])ck("qualification/"+role+"/"+k,has(x.execution,k)&&x.execution[k]===0);}
 return{schema:"p196.count_one_seventeen_h_four.source_data_report.v1",status:"SOURCE_ONLY_UNCOMPILED",source:ids.SOURCE,public:ids.PUBLIC,full:ids.FULL,api:ids.API,input_count:Object.keys(M.inputs).length,contracts:{own:A.declarations.length,imported:A.used_contracts.length,total:all.length,owners:new Set(all.map(d=>d.owner)).size},audit_counts:counts,mathematical_topics:T.topic_count,source_structure_checks:st.length,total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}