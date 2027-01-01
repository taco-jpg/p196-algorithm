function checkPrevious(I,M){
 const {H,P}=Function(I.TOOLS)(),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,p)=>checks.push({id,pass:p===true});
 const has=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const norm=s=>P.scanLean(s).replace(/\s+/g," ").trim();
 const clean=s=>s===null?null:s.slice(0,P.scanLean(s).trimEnd().length).trimEnd();
 for(const [role,id]of Object.entries(M.inputs)){
  ck("input/"+role+"/present",typeof I[role]==="string");
  if(typeof I[role]==="string")ck("input/"+role+"/identity",eq(H.ident(I[role]),id));
 }
 const A=JSON.parse(I.API),B=JSON.parse(I.PARENT_API),G=JSON.parse(I.GENERATOR),V=JSON.parse(I.INVERSE),S=JSON.parse(I.SUPPLY),T=JSON.parse(I.ARGUMENT);
 const namespace="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneEightPreviousPorts";
 const parentNS="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneEightAThirteen";
 const own=n=>A.declarations.find(d=>d.name===n);
 const record=own("KappaZeroCountOneEightActualPreviousAt"),local=own("actual_count_one_eight_previous_ports"),contradiction=own("actual_count_one_eight_previous_impossible"),at=own("KappaZeroCountOneEightExcludedAt"),data=own("SeventeenHighEighteenKappaZeroCountOneEightExcludedData"),end=own("seventeen_high_eighteen_kappa_zero_count_one_eight_excluded");
 const oldData=B.declarations.find(d=>d.name==="SeventeenHighEighteenKappaZeroCountOneEightAThirteenData"),oldEnd=B.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_one_eight_a_thirteen");
 ck("source/selected",H.ident(I.SOURCE).git_blob==="d53781a5578f72e953ccd1a2e35a216390a13e01");
 ck("source/partial",H.ident(I.PARTIAL_SOURCE).git_blob==="640d63854e65ee6ec7edeb724b0bef4c6f7d01e0");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+namespace]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+namespace]));
 ck("source/import",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196."+parentNS]));
 ck("source/own-qualified",A.module===namespace&&A.declarations.every(d=>d.namespace===namespace&&d.qualified===namespace+"."+d.name));
 ck("source/no-unsupported-proof-token",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("source/options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 ck("api/counts",A.declarations.length===11&&A.used_contracts.length===225);
 ck("api/inherited-contracts",eq(A.used_contracts,[...B.declarations,...B.used_contracts]));
 const all=[...A.declarations,...A.used_contracts];
 for(const d of all){
  const body=d.owner===H.ident(I.SOURCE).git_blob?I.SOURCE:I["OWNER_"+d.owner];
  if(typeof body!=="string")throw Error("Missing source owner "+d.owner);
  const actual=P.apiDecl(body,d.name,d.owner);
  actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const key of Object.keys(actual))ck("contract/"+d.qualified+"/"+key,eq(actual[key],d[key]));
 }
 ck("api/public-arguments",eq([record.arity,local.arity,at.arity,data.arity,end.arity],[12,17,12,12,17]));
 ck("api/local-arguments",eq(local.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","eight","room","earlier","qEight"]));
 ck("api/contradiction-arguments",contradiction.arity===18&&eq(contradiction.args,[...local.args,"middleNine"]));
 ck("api/original17-binders",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args));
 ck("api/whole-parent-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/five-private-copies",A.copied_private.length===5);
 for(const cp of A.copied_private){
  const donor=P.apiDecl(I.PARENT_SOURCE,cp.name,H.ident(I.PARENT_SOURCE).git_blob);
  ck("copy/"+cp.name,cp.owner===H.ident(I.PARENT_SOURCE).git_blob&&own(cp.name).declaration===cp.declaration&&clean(donor.declaration)===cp.declaration);
 }
 ck("api/seven-partial-declarations",A.retained_partial_declarations.length===7);
 for(const d of A.retained_partial_declarations){
  const old=P.apiDecl(I.PARTIAL_SOURCE,d.name,H.ident(I.PARTIAL_SOURCE).git_blob);
  old.body=clean(old.body);old.declaration=clean(old.declaration);
  ck("partial/"+d.name+"/record",eq(old,d));
  ck("partial/"+d.name+"/literal-selected",own(d.name).declaration===d.declaration);
 }
 const carry=A.primitive_carry;
 ck("api/primitive-owner",carry.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&carry.declared_namespace==="DecimalDigits");
 ck("api/primitive-span",I["OWNER_"+carry.source.git_blob].slice(carry.offset_utf16,carry.end_utf16)===carry.body);
 ck("api/primitive-identity",eq(H.ident(carry.body),carry.identity));
 function auditCounts(body){
  let arguments_=0,terminal=0,recursive=0,constructor=0;
  const bs=P.assertionBlocks(body);
  for(const block of bs){
   const t=P.scanLean(block);arguments_+=P.binderArgs(t.slice(7,P.topColon(t))).length;
   let depth=0,at=-1;
   for(let j=0;j<t.length-1;j++){if("([{".includes(t[j]))depth++;else if(")]}".includes(t[j]))depth--;else if(depth===0&&t[j]===":"&&t[j+1]==="="){at=j;break;}}
   if(at<0)throw Error("Missing assertion assignment");
   const proof=t.slice(at+2).trim();
   if(/^(?:by\s+)?(?:exact\s+)?(?:Iff\.)?rfl\s*$/.test(proof))terminal++;
   else if(/\brfl\b/.test(proof))recursive++;
   else if(/exact\s+⟨h\.width,\s*h\.columns,\s*h\.carry_bounds,\s*h\.digits⟩/.test(proof))constructor++;
  }
  return{assertions:bs.length,arguments:arguments_,terminal,recursive,constructor,complete_bodies:terminal+recursive+constructor};
 }
 const pubCount=auditCounts(I.PUBLIC),fullCount=auditCounts(I.FULL),parentCount=auditCounts(I.PARENT_FULL);
 ck("audit/public-counts",eq(pubCount,{assertions:5,arguments:70,terminal:3,recursive:0,constructor:0,complete_bodies:3}));
 ck("audit/full-counts",eq(fullCount,{assertions:620,arguments:6845,terminal:357,recursive:5,constructor:1,complete_bodies:363}));
 ck("audit/parent-counts",eq(parentCount,{assertions:615,arguments:6775,terminal:354,recursive:5,constructor:1,complete_bodies:360}));
 const pubRebuilt=G.public_prefix+G.public_examples.map((x,i)=>x.text+"\n\n"+G.public_suffix_queries[i]).join("\n\n")+"\n";
 ck("audit/public-reconstruction",pubRebuilt===I.PUBLIC);
 ck("audit/full-reconstruction",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL);
 ck("audit/parent-identity",eq(G.parent_full,H.ident(I.PARENT_FULL)));
 ck("audit/own-source-import",I.PUBLIC.startsWith("import P196."+namespace+"\n")&&I.FULL.startsWith("import P196."+namespace+"\n"));
 for(const [i,d]of [record,local,at,data,end].entries()){
  ck("audit/own-complete-type-body/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));
  ck("audit/own-query/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified);
  ck("source/own-query/"+i,I.SOURCE.includes("#print axioms "+d.qualified));
 }
 const bs=P.assertionBlocks(I.FULL),parentBs=P.assertionBlocks(I.PARENT_FULL),pubBs=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<parentBs.length;i++)ck("audit/parent-assertion/"+i,bs[i]===parentBs[i]);
 for(let i=0;i<5;i++)ck("audit/appended/"+i,bs[parentBs.length+i]===pubBs[i]);
 for(const role of ["PUBLIC","FULL"]){
  const body=I[role],first=body.indexOf(G.public_examples[0].text);
  ck("audit/namespace-before-first/"+role,body.indexOf("open "+namespace+"\n")>=0&&body.indexOf("open "+namespace+"\n")<first);
  ck("audit/valid-namespace-lines/"+role,body.split("\n").filter(x=>/^(?:open|namespace|end)\b/.test(x)).every(x=>/^(?:namespace|end)\s+[A-Za-z0-9_.]+$/.test(x)||/^open\s+[A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*(?:\s+\([A-Za-z0-9_.]+(?:\s+[A-Za-z0-9_.]+)*\))?$/.test(x)));
 }
 const selectedOpens=I.FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x));
 const inheritedOpens=I.PARENT_FULL.split("\n").filter(x=>/^open\s+.*\(/.test(x));
 ck("audit/selective-opens-literal",eq(selectedOpens,inheritedOpens));
 ck("audit/selective-open-exact-seven",selectedOpens.length===7&&selectedOpens.every(x=>x==="open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)"));
 const structure=[
 ["whole-retained-first",end.body.includes("refine ⟨retained, ?_⟩")],
 ["same-parent-once",end.body.split("have retained := seventeen_high_eighteen_kappa_zero_count_one_eight_a_thirteen").length===2],
 ["same-count",end.body.includes("supplied.2 count positive bounded walk eighteen")],
 ["same-entry",end.body.includes("have exactEntry := known.2.2 countOne")&&end.body.includes("have seven := exactEntry.1")],
 ["same-system",end.body.includes("have system := old.1.1.1")],
 ["same-A-room",end.body.includes("have lastA := incoming.1.1.2.2.1")&&end.body.includes("have room := lastA.2.1")],
 ["before-i-minus-six",end.body.includes("have previousNine := before (i - 6) (by omega)")&&end.body.includes("3 + (i - 6) = i + 2 * count - 5 := by omega")],
 ["before-i-minus-five",end.body.includes("have middleNine := before (i - 5) (by omega)")&&end.body.includes("3 + (i - 5) = i + 2 * count - 4 := by omega")],
 ["retained-two-before-states",end.body.includes("⟨exactEntry.2, previousNine, middleNine, ?_⟩")],
 ["same-Q8-Q17-disjunction",end.body.includes("rcases exactEntry.2.1.1.2.2 with eightMode | seventeenMode")],
 ["Q8-original-contradiction",norm(end.body).includes("system (by omega) room exactEntry.2 eightMode.1 middleNine")],
 ["Q17-existing-field",end.body.includes("· exact seventeenMode.1")],
 ["A-predecessor-cell",local.body.includes("actual_growing_cell L a (s - 5) aa endA (by omega) (by omega)")],
 ["both-preceding-A-quotients",local.body.includes("folded_carry_transition a L (s - 6)")&&local.body.includes("have farLow := farCarry.1")&&local.body.includes("have farBack := farCarry.2")],
 ["R-same-outgoing-cuts",local.body.includes("actual_ng_cell W r (s - 5) ar endR")&&local.body.includes("mapR (s - 5) (by omega), rIn, rInner")],
 ["A-R-joint-conclusion",norm(local.body).includes("a (s - 6) = 9 ∧ carry a (s - 6) = 0 ∧ carry a (L - (s - 6)) = 1 ∧ r (s - 5) = 9")],
 ["U-actual-cell",local.body.includes("actual_ng_cell W u (s - 5) au endU")&&local.body.includes("uIn, uInner, uEighteen")],
 ["V-actual-cell",local.body.includes("actual_ng_cell W v (s - 5) av endV")&&local.body.includes("mapV (s - 5) (by omega), vIn, vInner")],
 ["actual-correlated-Q",norm(local.body).includes("q (s - 5) = 13 + 2 * carry u (s - 5) + carry v (s - 5)")],
 ["actual-Q-producer-used",contradiction.body.includes("have actual := actual_count_one_eight_previous_ports")],
 ["parent-flat-and-ten",contradiction.body.includes("have flat := earlier.1.1.1")&&contradiction.body.includes("have qTen := earlier.1.2 qEight")],
 ["Q8-reflected-next",contradiction.body.includes("have qBack : carry q (W - (s - 3)) = 0")],
 ["actual-growing-Q",contradiction.body.includes("actual_growing_cell W q (s - 4) aq endQ (by omega) (by omega)")],
 ["actual-earlier-Q-transition",contradiction.body.includes("folded_carry_transition q W (s - 5) (by omega) aq.2.2.2.1")],
 ["actual-Q-bounds",contradiction.body.includes("have qBits := carry_bounded q W aq.2.2.1")],
 ["all-four-Q-cuts",norm(contradiction.body).includes("carry q (s - 4) = 1 ∧ carry q (W - (s - 4)) = 1 ∧ carry q (s - 3) = 1 ∧ carry q (W - (s - 5)) = 1")],
 ["outer-before-H",contradiction.body.indexOf("have qCurrentCuts")<contradiction.body.indexOf("have hEquation")],
 ["H-full-equation",contradiction.body.includes("have hEquation : h (s - 4) + 8 = q (s - 5) := by omega")],
 ["H-range",contradiction.body.includes("have hRange : 5 ≤ h (s - 4) ∧ h (s - 4) ≤ 8 := by omega")],
 ["full-flat-consumption",norm(contradiction.body).includes("rcases flat with ⟨hNine, pNine, currentBand, hLow, hInner, pLow, pInner⟩")],
 ["actual-current-H",contradiction.body.includes("actual_ng_cell P h (s - 3) ah endH")],
 ["actual-current-P",contradiction.body.includes("actual_ng_cell P p (s - 3) ap endP")],
 ["true-H-current-cuts",contradiction.body.includes("have hCurrent : carry h (s - 3) = 0 ∧ carry h (P - (s - 3)) = 1")],
 ["true-P-current-cuts",contradiction.body.includes("have pCurrent : carry p (s - 3) = 0 ∧ carry p (P - (s - 3)) = 1")],
 ["original-middle-G",contradiction.body.includes("have middleG : g (s - 4) = 9 := middleNine.1.1.1")],
 ["actual-middle-H",contradiction.body.includes("actual_ng_cell P h (s - 4) ah endH")&&contradiction.body.includes("hCurrent.1, hCurrent.2")],
 ["actual-middle-P",contradiction.body.includes("actual_ng_cell P p (s - 4) ap endP")&&contradiction.body.includes("pCurrent.1, pCurrent.2")],
 ["same-P-upper",contradiction.body.includes("have pUpper : p (s - 4) ≤ 9 := by omega")],
 ["same-P-lower",contradiction.body.includes("have pLower : 11 ≤ p (s - 4) := by omega")],
 ["count-cap-retained",data.body.includes("count ≤ 2 ∧")],
 ["same-five-guard-order",data.body.indexOf("carry r (i + 2 * count + 1) = 0 →")<data.body.indexOf("EighteenKappaZeroAProfileAt")],
 ["no-new-flat-caller",!local.binders.includes("FlatNineAt")&&!contradiction.binders.includes("FlatNineAt")&&end.binders===oldEnd.binders],
 ["same-final-record",norm(at.body)===norm("KappaZeroCountOneEightAThirteenAt L W P a r u v q h p g s ∧ GrowingCoupledNineAt W P q h p g (s - 5) ∧ GrowingCoupledNineAt W P q h p g (s - 4) ∧ q (s - 3) = 17")]
 ];
 for(const [id,p]of structure)ck("source-structure/"+id,p);
 const clauses=[
 "KappaZeroCountOneEightAThirteenAt L W P a r u v q h p g s","q (s - 3) = 8",
 "a (s - 6) = 9","carry a (s - 6) = 0","carry a (L - (s - 6)) = 1",
 "r (s - 5) = 9","carry r (s - 5) = 0","carry r (W - (s - 5)) = 0",
 "u (s - 5) = 18","carry u (W - (s - 5)) = 1",
 "v (s - 5) = 16 + carry u (s - 5)","carry v (W - (s - 5)) = 1",
 "carry u (s - 5) ≤ 1","carry v (s - 5) ≤ 1",
 "q (s - 5) = 13 + 2 * carry u (s - 5) + carry v (s - 5)"
 ];
 for(const [i,c]of clauses.entries())ck("result/actual-clause/"+i,norm(record.body).includes(norm(c)));
 function replay(start,spans,reverse=false){
  for(const span of reverse?[...spans].reverse():spans){
   const from=reverse?span.after:span.before,to=reverse?span.before:span.after;
   if(start.split(from).length-1!==1)throw Error("Nonunique adapter span");
   start=start.replace(from,()=>to);
  }return start;
 }
 const pairs=[[oldData.declaration,data.declaration],[oldEnd.header,end.header],[oldEnd.body,end.body]];
 ck("inverse/three-adapters-six-spans",V.adapters.length===3&&V.literal_adapter_sites===6&&eq(V.adapters.map(x=>x.spans.length),[2,2,2]));
 V.adapters.forEach((v,i)=>{
  ck("inverse/adapter-before/"+i,eq(v.before,H.ident(pairs[i][0])));
  ck("inverse/adapter-after/"+i,eq(v.after,H.ident(pairs[i][1])));
  ck("inverse/adapter-forward/"+i,replay(pairs[i][0],v.spans)===pairs[i][1]);
  ck("inverse/adapter-reverse/"+i,replay(pairs[i][1],v.spans,true)===pairs[i][0]);
 });
 const X=V.partial_extension;
 ck("inverse/partial-before",eq(X.before,H.ident(I.PARTIAL_SOURCE)));
 ck("inverse/partial-after",eq(X.after,H.ident(I.SOURCE)));
 ck("inverse/two-partial-insertions",X.spans.length===2&&X.spans.every(x=>x.after.includes(x.before)));
 ck("inverse/partial-forward",replay(I.PARTIAL_SOURCE,X.spans)===I.SOURCE);
 ck("inverse/partial-reverse",replay(I.SOURCE,X.spans,true)===I.PARTIAL_SOURCE);
 for(const d of X.retained_declarations)ck("inverse/partial-literal/"+d.name,eq(d.identity,H.ident(own(d.name).declaration)));
 ck("inverse/base",eq(V.before,H.ident("")));
 ck("inverse/selected",eq(V.after,H.ident(I.SOURCE)));
 ck("inverse/full-forward",V.forward.offset===0&&V.forward.delete===""&&V.forward.insert===I.SOURCE);
 ck("inverse/full-reverse",V.inverse.offset===0&&V.inverse.delete===I.SOURCE&&V.inverse.insert==="");
 ck("inverse/no-tree-change",has(V,"verified_tree_mutations")&&V.verified_tree_mutations===0);
 ck("supply/original17",S.original_inputs.arity===17&&S.original_inputs.header===end.header&&eq(S.original_inputs.args,end.args));
 ck("supply/local17",S.local_actual_supplier.arity===17&&S.local_actual_supplier.header===local.header&&eq(S.local_actual_supplier.args,local.args));
 ck("supply/private18",S.contradiction_supplier.arity===18&&S.contradiction_supplier.header===contradiction.header&&eq(S.contradiction_supplier.args,contradiction.args));
 ck("supply/no-new-input",has(S,"new_caller_inputs")&&S.new_caller_inputs===0);
 ck("supply/fifteen-bindings",S.bindings.length===15);
 for(const [k,v]of Object.entries(S.preserved))ck("supply/preserved/"+k,v===true);
 for(const [k,v]of Object.entries(S.new_assumptions))ck("supply/no-new/"+k,v===false);
 ck("supply/source",eq(S.source,H.ident(I.SOURCE)));
 ck("supply/partial",eq(S.preserved_partial,H.ident(I.PARTIAL_SOURCE)));
 ck("supply/parent-construction-status",S.dependency.status_at_construction==="PARENT_INDEPENDENT_PEER_PENDING_WITH_ROOT");
 ck("argument/topics",T.topic_count===34&&T.topics.length===34&&T.topics.every(x=>x.length===2));
 ck("argument/source",eq(T.source,H.ident(I.SOURCE)));
 ck("argument/root-contribution",T.contribution.root.includes("coupled")&&T.contribution.agent390.includes("formalized"));
 ck("argument/remaining",eq(T.remaining,S.remaining)&&T.remaining.length===3);
 for(const role of ["API","SUPPLY","ARGUMENT"]){const r=JSON.parse(I[role]);for(const k of ["native","lean","host","provider","ref","enumeration"])ck("qualification/"+role+"/"+k,has(r.execution,k)&&r.execution[k]===0);}
 return{schema:"p196.count_one_eight_previous.source_data_report.v1",status:"SOURCE_ONLY_UNCOMPILED",source:H.ident(I.SOURCE),public:H.ident(I.PUBLIC),full:H.ident(I.FULL),api:H.ident(I.API),input_count:Object.keys(M.inputs).length,contracts:{own:A.declarations.length,imported:A.used_contracts.length,total:all.length,imported_owners:new Set(A.used_contracts.map(d=>d.owner)).size},audit_counts:{public:pubCount,full:fullCount,parent:parentCount},mathematical_topics:T.topic_count,source_structure_checks:structure.length,total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}