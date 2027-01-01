function checkOnePhase(I,M) {
 const {H,P}=Function(I.TOOLS)(),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 const clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 const identities={},byOwner={};
 for(const [role,id]of Object.entries(M.inputs)){
  ck("input/"+role+"/present",typeof I[role]==="string");
  if(typeof I[role]==="string"){identities[role]=H.ident(I[role]);ck("input/"+role+"/identity",eq(identities[role],id));byOwner[identities[role].git_blob]=I[role];}
 }
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),C=JSON.parse(I.CORE_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT),J=JSON.parse(I.DEPENDENCY);
 const ns="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneSeventeenOnePhase",cns="Direct196Nongrowth.TwoEntryEarlierQOneFlatTransport";
 const d=n=>A.declarations.find(x=>x.name===n);
 const pred=d("KappaZeroCountOneSeventeenOnePhysicalAt"),local=d("actual_count_one_seventeen_one_physical"),at=d("KappaZeroCountOneSeventeenOneAt"),data=d("SeventeenHighEighteenKappaZeroCountOneSeventeenOneData"),end=d("seventeen_high_eighteen_kappa_zero_count_one_seventeen_one"),core=A.core_declarations[0];
 const oldData=B.declarations.find(x=>x.name==="SeventeenHighEighteenKappaZeroCountOneSeventeenPredecessorData"),oldEnd=B.declarations.find(x=>x.name==="seventeen_high_eighteen_kappa_zero_count_one_seventeen_predecessor");
 const donor=A.used_contracts[A.used_contracts.length-1];
 ck("source/main-pin",identities.SOURCE.git_blob==="3184ddef13e32c72fc8e9ddf4dbe072b39833392");
 ck("source/core-pin",identities.CORE_SOURCE.git_blob==="7d0363e23e26f1537a583e94f0c095b2f1aae052");
 ck("source/partial-pin",identities.PARTIAL_SOURCE.git_blob==="eed901943a7c6aa64220518c040f28c7b37f2c7e");
 for(const [role,namespace,imports]of [
  ["SOURCE",ns,["P196."+B.module,"P196."+cns]],
  ["CORE_SOURCE",cns,["P196.Direct196Nongrowth.TwoEntryEarlierQOnePortTransport"]]]) {
  const s=I[role];
  ck(role+"/namespace",eq(s.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+namespace]));
  ck(role+"/end",eq(s.split("\n").filter(x=>/^end\b/.test(x)),["end "+namespace]));
  ck(role+"/imports",eq([...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),imports));
  ck(role+"/options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
  ck(role+"/no-unsupported-proof-token",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(s)));
 }
 const own=[...A.declarations,...A.core_declarations],all=[...own,...A.used_contracts];
 ck("api/counts",A.declarations.length===10&&A.core_declarations.length===1&&A.used_contracts.length===248&&all.length===259);
 ck("api/inherited-contracts",eq(A.used_contracts.slice(0,-1),[...B.declarations,...B.used_contracts]));
 ck("api/extra-donor",donor.qualified==="Direct196Nongrowth.TwoEntryEarlierQOnePortTransport.earlier_q_one_from_before_ports"&&donor.owner===identities.CORE_DONOR_SOURCE.git_blob);
 ck("api/all-unique-qualified",new Set(all.map(x=>x.qualified)).size===all.length);
 for(const contract of all){
  const src=byOwner[contract.owner];if(typeof src!=="string")throw Error("Missing owner "+contract.owner);
  const actual=P.apiDecl(src,contract.name,contract.owner);actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const key of Object.keys(actual))ck("contract/"+contract.qualified+"/"+key,eq(actual[key],contract[key]));
 }
 ck("api/main-namespace",A.declarations.every(x=>x.namespace===ns&&x.qualified===ns+"."+x.name));
 ck("api/core-namespace",core.namespace===cns&&core.qualified===cns+"."+core.name);
 ck("api/public-arguments",eq([pred.arity,local.arity,at.arity,data.arity,end.arity],[12,18,12,12,17]));
 ck("api/core12",core.arity===12&&eq(core.args,["W","P","q","h","p","g","k","n","before","inside","qOne","flat"]));
 ck("api/physical18",eq(local.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","eight","room","earlier","qOne","phase"]));
 ck("api/original17-binders",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args));
 ck("api/whole-parent-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/core-only-removed-qEight",core.binders===donor.binders.replace("    (qEight : q (5 + n) = 8)\n","")&&core.type===donor.type);
 ck("api/core-donor-five-spans",A.core_donor.spans.length===5&&A.core_donor.old_arity===13&&A.core_donor.new_arity===12&&A.core_donor.new_caller_premises===0);
 ck("api/private-copies",A.copied_private.length===5);
 for(const cp of A.copied_private){
  const exact=P.apiDecl(byOwner[cp.owner],cp.name,cp.owner);
  ck("copy/"+cp.name,cp.owner===identities.PARENT_SOURCE.git_blob&&d(cp.name).declaration===cp.declaration&&clean(exact.declaration)===cp.declaration);
  ck("copy/"+cp.name+"/privacy",cp.declaration.startsWith("private "));
 }
 ck("partial/seven-declarations",A.retained_partial_declarations.length===7);
 for(const x of A.retained_partial_declarations){
  const exact=P.apiDecl(I.PARTIAL_SOURCE,x.name,identities.PARTIAL_SOURCE.git_blob);
  ck("partial/"+x.name,clean(exact.declaration)===x.declaration&&d(x.name).declaration===x.declaration&&eq(H.ident(x.declaration),x.identity));
 }
 ck("core-api/selection",eq(C.source,identities.CORE_SOURCE)&&eq(C.public,identities.CORE_PUBLIC)&&eq(C.combined_full,identities.FULL)&&eq(C.combined_api,identities.API));
 ck("core-api/full-own",eq(C.declarations,[core]));
 ck("core-api/eight-suppliers",C.used_contracts.length===8&&C.used_contracts.every(x=>A.used_contracts.some(y=>eq(x,y))));
 const carry=A.primitive_carry,carrySrc=byOwner[carry.source.git_blob];
 ck("carry/declared-owner",carry.declared_namespace==="DecimalDigits"&&carry.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 ck("carry/exact-span",carrySrc.slice(carry.offset_utf16,carry.end_utf16)===carry.body&&eq(H.ident(carry.body),carry.identity));
 function auditCounts(body){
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
 }
 const counts={public:auditCounts(I.PUBLIC),core_public:auditCounts(I.CORE_PUBLIC),full:auditCounts(I.FULL),parent:auditCounts(I.PARENT_FULL)};
 ck("audit/public-counts",eq(counts.public,{assertions:5,arguments:71,terminal:3,recursive:0,constructor:0,complete_bodies:3}));
 ck("audit/core-counts",eq(counts.core_public,{assertions:1,arguments:12,terminal:0,recursive:0,constructor:0,complete_bodies:0}));
 ck("audit/full-counts",eq(counts.full,{assertions:631,arguments:6992,terminal:363,recursive:5,constructor:1,complete_bodies:369}));
 ck("audit/parent-counts",eq(counts.parent,{assertions:625,arguments:6909,terminal:360,recursive:5,constructor:1,complete_bodies:366}));
 ck("audit/public-exact-rebuild",G.public_prefix+G.public_examples.map((x,i)=>x.text+"\n\n"+G.public_suffix_queries[i]).join("\n\n")+"\n"===I.PUBLIC);
 ck("audit/core-public-exact",G.core_public_body===I.CORE_PUBLIC&&G.core_example===P.publicExample(core)&&G.core_query==="#print axioms "+core.qualified);
 ck("audit/full-exact-rebuild",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL);
 ck("audit/parent-pin",eq(G.parent_full,identities.PARENT_FULL));
 const ps=[pred,local,at,data,end];
 for(const [i,x]of ps.entries()){
  ck("audit/own-example/"+i,G.public_examples[i].qualified===x.qualified&&G.public_examples[i].text===P.publicExample(x));
  ck("audit/own-query/"+i,G.public_suffix_queries[i]==="#print axioms "+x.qualified&&I.SOURCE.includes("#print axioms "+x.qualified));
 }
 ck("audit/core-source-query",I.CORE_SOURCE.includes("#print axioms "+core.qualified));
 const fb=P.assertionBlocks(I.FULL),pb=P.assertionBlocks(I.PARENT_FULL),ob=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<pb.length;i++)ck("audit/parent-literal/"+i,fb[i]===pb[i]);
 ck("audit/core-appended",fb[pb.length]===P.publicExample(core));
 for(let i=0;i<ob.length;i++)ck("audit/own-appended/"+i,fb[pb.length+1+i]===ob[i]);
 const oldCore=pb.filter(x=>x.includes(donor.qualified));
 ck("audit/donor-inherited-once-complete",oldCore.length===1&&oldCore[0]===P.publicExample(donor));
 for(const [role,namespace,example]of [["PUBLIC",ns,P.publicExample(pred)],["CORE_PUBLIC",cns,P.publicExample(core)],["FULL",cns,P.publicExample(core)],["FULL",ns,P.publicExample(pred)]]){
  const s=I[role],op=s.indexOf("open "+namespace+"\n"),ex=s.indexOf(example);
  ck("audit/namespace/"+role+"/"+namespace,op>=0&&ex>=0&&op<ex);
 }
 for(const role of ["PUBLIC","CORE_PUBLIC","FULL"]){
  ck("audit/valid-namespace-lines/"+role,I[role].split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 ck("audit/inherited-selective-opens",eq(I.FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x)),I.PARENT_FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x))));
 function replay(s,spans,inverse=false){
  for(const e of inverse?[...spans].reverse():spans){const from=inverse?e.after:e.before,to=inverse?e.before:e.after;if(s.slice(e.offset,e.offset+from.length)!==from)throw Error("positional delta mismatch");s=s.slice(0,e.offset)+to+s.slice(e.offset+from.length);}return s;
 }
 const pairs=[
 ["core",V.core_donor,donor.declaration,core.declaration],
 ["partial",V.partial_extension,I.PARTIAL_SOURCE,I.SOURCE],
 ["Data",V.parent_Data_adapter,oldData.declaration,data.declaration],
 ["header",V.parent_endpoint_header_adapter,oldEnd.header,end.header]];
 for(const [label,x,first,last]of pairs){ck("inverse/"+label+"/before",eq(x.before,H.ident(first)));ck("inverse/"+label+"/after",eq(x.after,H.ident(last)));ck("inverse/"+label+"/forward",replay(first,x.spans)===last);ck("inverse/"+label+"/reverse",replay(last,x.spans,true)===first);}
 ck("inverse/site-counts",eq(pairs.map(x=>x[1].spans.length),[5,2,2,2]));
 for(const [i,x]of V.new_modules.entries()){const s=i===0?I.CORE_SOURCE:I.SOURCE;ck("inverse/new/"+i,eq(x.before,H.ident(""))&&eq(x.after,H.ident(s))&&x.forward.offset===0&&x.forward.delete===""&&x.forward.insert===s&&x.inverse.offset===0&&x.inverse.delete===s&&x.inverse.insert==="");}
 ck("inverse/ref-zero",has(V,"verified_tree_mutations")&&V.verified_tree_mutations===0);
 const structure=[
 ["parent-called-once",end.body.split("have retained := seventeen_high_eighteen_kappa_zero_count_one_seventeen_predecessor").length===2],
 ["whole-parent-first",end.body.includes("refine ⟨retained, ?_⟩")],
 ["same-count-walk",end.body.includes("supplied.2 count positive bounded walk eighteen")],
 ["same-guard-chain",end.body.includes("profileSupply regularNine uOutZero vOutOne nextVFourteen kappaZero")],
 ["same-count-one",end.body.includes("have exactEntry := known.2.2 countOne")],
 ["same-old-record-first",end.body.includes("refine ⟨exactEntry.1, exactEntry.2, ?_⟩")],
 ["same-system",end.body.includes("have system := old.1.1.1")],
 ["actual-A-room",end.body.includes("have lastA := incoming.1.1.2.2.1")&&end.body.includes("have room := lastA.2.1")],
 ["original-i-bound",end.body.includes("have seven := exactEntry.1")],
 ["w-index",end.body.includes("4 + (i - 6) = i + 2 * count - 4 := by omega")],
 ["z-index",end.body.includes("5 + (i - 6) = i + 2 * count - 3 := by omega")],
 ["same-old-next-flat",end.body.includes("have oldEntry := exactEntry.2.1.1.1.1")&&end.body.includes("using oldEntry.1")],
 ["shared-core-once",end.body.split("have phase := earlier_q_one_from_before_flat").length===2],
 ["same-before-core",norm(end.body).includes("W P q h p g k (i - 6) before (by omega)")],
 ["same-physical-attachment",norm(end.body).includes("system (by omega) room exactEntry.2 qOne phase")],
 ["no-Q8-core-binder",!core.binders.includes("qEight")&&!core.body.includes("qZReflected")],
 ["core-current-inner-bit",core.body.includes("qWOuterBit, _qWBackBit, qWInnerBit")],
 ["core-Q1-current-cell",core.body.includes("rw [GrowingAdjacentTransition, wPrevious, wNext, wQReflected, qOne] at qW")],
 ["core-true-Q1-ports",norm(core.body).includes("carry q (5 + n) = 0 ∧ carry q (W - (4 + n)) = 0")],
 ["core-original-H1-contradiction",core.body.includes("have requiredH : h (3 + n) = 12")&&core.body.includes("have upperH : h (3 + n) ≤ 10")],
 ["core-complete-conclusion",core.type===donor.type],
 ["actual-Q1-UVR-disjunction",local.body.includes("rcases earlier.2.1 with oneMode | tenMode")],
 ["actual-A-parent-disjunction",local.body.includes("rcases earlier.2.2 with")&&local.body.includes("rcases alternatives with oneMode | tenMode")],
 ["no-next-Q-cast",!local.body.includes("TenCarryPhaseAt")],
 ["same-e-next-index",local.body.includes("s - 5 + 1 = s - 4 := by omega")],
 ["same-e-previous-index",local.body.includes("s - 5 - 1 = s - 6 := by omega")],
 ["same-f-next-index",local.body.includes("s - 6 + 1 = s - 5 := by omega")],
 ["actual-V-cell",local.body.includes("actual_ng_cell W v (s - 5) av endV")&&local.body.includes("mapV (s - 5) (by omega), vIn, vBack")],
 ["actual-U-cell",local.body.includes("actual_ng_cell W u (s - 5) au endU")&&local.body.includes("mapU (s - 5) (by omega), uIn, uBack")],
 ["actual-R-cell",local.body.includes("actual_ng_cell W r (s - 5) ar endR")&&local.body.includes("mapR (s - 5) (by omega), rIn, rBack")],
 ["actual-growing-A",local.body.includes("actual_growing_cell L a (s - 5) aa endA")&&norm(local.body).includes("aNine, aIn, aBack, aOut, aInner")],
 ["both-prior-A-quotients",local.body.includes("have farALow := farCarry.1")&&local.body.includes("have farABack := farCarry.2")],
 ["actual-f-A-bound",local.body.includes("have farAInBound := aBits (s - 6) (by omega)")],
 ["actual-Q-inner-bound",local.body.includes("have qInnerBound := qBits (W - (s - 3)) (by omega)")],
 ["actual-Q-current-back-zero",local.body.includes("have qBackZero : carry q (W - (s - 4)) = 0 := by omega")],
 ["actual-Q-prior-quotients",local.body.includes("have previousQLow := previousQ.1")&&local.body.includes("have previousQBack := previousQ.2")],
 ["retained-phase-case-analysis",local.body.includes("rcases modes with fourMode | nineMode")&&local.body.includes("rcases priorQ with qThree | qTwelve")&&local.body.includes("rcases priorQ with qEight | qSeventeen")],
 ["no-independent-bit-split",!/\b(?:by_cases|interval_cases|decide)\b/.test(local.body)],
 ["full-phase-returned",norm(local.body).includes("⟨earlier, phase, qInBound, previousRInBound, farAInBound,")],
 ["conditional-full-flat",local.body.includes("have actualFlat : carry r (s - 5) = 1 → FlatNineAt P h p g (s - 4)")&&local.body.includes("exact nineMode.2.2.2.2.2.2.1")],
 ["whole-earlier-first",norm(pred.body).startsWith("KappaZeroCountOneSeventeenAPredecessorAt L W P a r u v q h p g s ∧ HighNineU11EarlierQOneAt")],
 ["conditional-Q1-at",norm(at.body)==="KappaZeroCountOneSeventeenAPredecessorAt L W P a r u v q h p g s ∧ (q (s - 4) = 1 → KappaZeroCountOneSeventeenOnePhysicalAt L W P a r u v q h p g s)"],
 ["count2-and-guards",data.body.includes("count ≤ 2")&&data.body.includes("count = 1 → 7 ≤ i")&&data.body.includes("carry r (i + 2 * count + 1) = 0 →")]
 ];
 for(const [id,p]of structure)ck("source-structure/"+id,p);
 const clauses=[
 "carry q (s - 4) ≤ 1","carry r (s - 5) ≤ 1","carry a (s - 6) ≤ 1",
 "a (s - 6) = 5 + carry q (s - 4)","carry a (L - (s - 6)) = 0",
 "r (s - 5) = 15 + carry q (s - 4)","carry r (W - (s - 5)) = 1",
 "u (s - 5) = 10 + 2 * carry q (s - 4) + carry r (s - 5)",
 "carry u (W - (s - 5)) = 1","carry u (s - 5) = (carry q (s - 4) + carry r (s - 5) + 1) / 2",
 "v (s - 5) = 1 + 4 * carry q (s - 4) + 2 * carry r (s - 5) + carry u (s - 5)",
 "carry v (W - (s - 5)) = 0","carry v (s - 5) + (carry q (s - 4) + carry r (s - 5)) % 2 = 1",
 "q (s - 5) = 3 + 9 * carry q (s - 4) + 5 * carry r (s - 5)",
 "h (s - 4) = 4 + 5 * carry r (s - 5)","p (s - 4) = 9",
 "carry h (s - 4) = 0","carry h (P - (s - 4)) = carry r (s - 5)",
 "carry p (s - 4) = 0","carry p (P - (s - 4)) = 1",
 "carry r (s - 5) = 1 → FlatNineAt P h p g (s - 4)"];
 for(const [i,c]of clauses.entries())ck("result/actual-correlated-clause/"+i,norm(pred.body).includes(norm(c)));
 ck("supply/raw17",S.original_inputs.arity===17&&S.original_inputs.header===end.header&&eq(S.original_inputs.args,end.args));
 ck("supply/shared12",S.shared_core.arity===12&&S.shared_core.header===core.header&&eq(S.shared_core.args,core.args));
 ck("supply/local18",S.local_physical_interface.arity===18&&S.local_physical_interface.header===local.header&&eq(S.local_physical_interface.args,local.args));
 ck("supply/no-new-caller",has(S,"new_caller_inputs")&&S.new_caller_inputs===0&&S.shared_core.replacement_caller_assumptions.length===0);
 ck("supply/bindings20",S.bindings.length===20&&S.shared_equations.length===13);
 for(const [k,v]of Object.entries(S.preserved))ck("supply/preserved/"+k,v===true);
 for(const [k,v]of Object.entries(S.new_assumptions))ck("supply/no-new/"+k,v===false);
 ck("supply/source",eq(S.source,identities.SOURCE)&&eq(S.core_source,identities.CORE_SOURCE));
 ck("supply/additive-dependency",eq(S.dependency.additive_current_join,identities.DEPENDENCY)&&S.dependency.status_at_source_construction==="E142_ROOT_PEER_PENDING");
 ck("dependency/e142-peer",J.parents[0].decision.git_blob==="3fc20a2850007c8a8a49479ab5136a86a43f40af"&&J.parents[0].reported_checks===4759&&J.parents[0].whole_read===true);
 ck("dependency/d537-peer",J.parents[1].decision.git_blob==="4fbcf43aea0353938951fca20c8bf0ac222b41ca"&&J.parents[1].reported_checks===4489&&J.parents[1].whole_read===true);
 for(const [i,p]of J.parents.entries())for(const k of ["decision","receipt"])ck("dependency/pinned/"+i+"/"+k,typeof byOwner[p[k].git_blob]==="string"&&eq(H.ident(byOwner[p[k].git_blob]),p[k]));
 ck("argument/topics38",T.topic_count===38&&T.topics.length===38&&T.topics.every(x=>x.length===2));
 ck("argument/source",eq(T.source,identities.SOURCE)&&eq(T.core_source,identities.CORE_SOURCE));
 ck("argument/equations",eq(T.shared_equations,S.shared_equations));
 ck("argument/remaining",eq(T.remaining,S.remaining)&&T.remaining.length===3);
 for(const role of ["API","CORE_API","SUPPLY","ARGUMENT","INVERSE"]){const r=JSON.parse(I[role]);for(const k of ["native","lean","host","provider","ref","enumeration"])ck("qualification/"+role+"/"+k,has(r.execution,k)&&r.execution[k]===0);}
 return{schema:"p196.count_one_seventeen_one_phase.source_data_report.v1",status:"SOURCE_ONLY_UNCOMPILED",source:identities.SOURCE,core_source:identities.CORE_SOURCE,public:identities.PUBLIC,core_public:identities.CORE_PUBLIC,full:identities.FULL,api:identities.API,input_count:Object.keys(M.inputs).length,contracts:{main:A.declarations.length,core:A.core_declarations.length,imported:A.used_contracts.length,total:all.length,owners:new Set(all.map(x=>x.owner)).size},audit_counts:counts,mathematical_topics:T.topic_count,source_structure_checks:structure.length,total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}