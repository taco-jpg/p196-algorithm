function checkThirteen(I,M){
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
 const namespace="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneEightAThirteen";
 const parentNS="Direct196Nongrowth.TwoEntryDirectFlatHighEighteenKappaZeroCountOneEightPriorTen";
 const own=n=>A.declarations.find(d=>d.name===n);
 const at=own("KappaZeroCountOneEightAThirteenAt"),data=own("SeventeenHighEighteenKappaZeroCountOneEightAThirteenData"),end=own("seventeen_high_eighteen_kappa_zero_count_one_eight_a_thirteen"),local=own("actual_count_one_eight_a_thirteen");
 const oldData=B.declarations.find(d=>d.name==="SeventeenHighEighteenKappaZeroCountOneEightPriorTenData"),oldEnd=B.declarations.find(d=>d.name==="seventeen_high_eighteen_kappa_zero_count_one_eight_prior_ten");
 ck("source/selected",H.ident(I.SOURCE).git_blob==="87c1bb2cbe44eb68c902d11a223f013aa27696d8");
 ck("source/namespace",eq(I.SOURCE.split("\n").filter(x=>/^namespace\b/.test(x)),["namespace "+namespace]));
 ck("source/end",eq(I.SOURCE.split("\n").filter(x=>/^end\b/.test(x)),["end "+namespace]));
 ck("source/import",eq([...I.SOURCE.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196."+parentNS]));
 ck("source/own-qualified",A.module===namespace&&A.declarations.every(d=>d.namespace===namespace&&d.qualified===namespace+"."+d.name));
 ck("source/no-unsupported-proof-token",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(P.scanLean(I.SOURCE)));
 ck("source/options",I.SOURCE.includes("set_option autoImplicit false")&&I.SOURCE.includes("set_option Elab.async false"));
 ck("api/counts",A.declarations.length===10&&A.used_contracts.length===215);
 ck("api/inherited-contracts",eq(A.used_contracts,[...B.declarations,...B.used_contracts]));
 const all=[...A.declarations,...A.used_contracts];
 for(const d of all){
  const body=d.owner===H.ident(I.SOURCE).git_blob?I.SOURCE:I["OWNER_"+d.owner];
  if(typeof body!=="string")throw Error("Missing source owner "+d.owner);
  const actual=P.apiDecl(body,d.name,d.owner);
  actual.body=clean(actual.body);actual.declaration=clean(actual.declaration);
  for(const key of Object.keys(actual))ck("contract/"+d.qualified+"/"+key,eq(actual[key],d[key]));
 }
 ck("api/public-arguments",eq([at.arity,data.arity,end.arity],[12,12,17]));
 ck("api/local-arguments",local.arity===18&&eq(local.args,["L","W","P","a","r","u","v","q","h","p","g","s","system","eight","room","profile","earlier","qEight"]));
 ck("api/original17-binders",end.binders===oldEnd.binders&&eq(end.args,oldEnd.args));
 ck("api/whole-parent-first",norm(end.type)===norm("("+oldEnd.type+") ∧ "+data.name+" "+data.args.join(" ")));
 ck("api/six-private-copies",A.copied_private.length===6);
 for(const cp of A.copied_private){
  const donor=P.apiDecl(I.PARENT_SOURCE,cp.name,H.ident(I.PARENT_SOURCE).git_blob);
  ck("copy/"+cp.name,cp.owner===H.ident(I.PARENT_SOURCE).git_blob&&own(cp.name).declaration===cp.declaration&&clean(donor.declaration)===cp.declaration);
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
 ck("audit/public-counts",eq(pubCount,{assertions:3,arguments:41,terminal:2,recursive:0,constructor:0,complete_bodies:2}));
 ck("audit/full-counts",eq(fullCount,{assertions:615,arguments:6775,terminal:354,recursive:5,constructor:1,complete_bodies:360}));
 ck("audit/parent-counts",eq(parentCount,{assertions:612,arguments:6734,terminal:352,recursive:5,constructor:1,complete_bodies:358}));
 const pubRebuilt=G.public_prefix+G.public_examples.map((x,i)=>x.text+"\n\n"+G.public_suffix_queries[i]).join("\n\n")+"\n";
 ck("audit/public-reconstruction",pubRebuilt===I.PUBLIC);
 ck("audit/full-reconstruction",G.full_prefix+I.PARENT_FULL+G.full_suffix===I.FULL);
 ck("audit/parent-identity",eq(G.parent_full,H.ident(I.PARENT_FULL)));
 ck("audit/own-source-import",I.PUBLIC.startsWith("import P196."+namespace+"\n")&&I.FULL.startsWith("import P196."+namespace+"\n"));
 for(const [i,d]of [at,data,end].entries()){
  ck("audit/own-complete-type-body/"+i,G.public_examples[i].qualified===d.qualified&&G.public_examples[i].text===P.publicExample(d));
  ck("audit/own-query/"+i,G.public_suffix_queries[i]==="#print axioms "+d.qualified);
 }
 const bs=P.assertionBlocks(I.FULL),parentBs=P.assertionBlocks(I.PARENT_FULL),pubBs=P.assertionBlocks(I.PUBLIC);
 for(let i=0;i<parentBs.length;i++)ck("audit/parent-assertion/"+i,bs[i]===parentBs[i]);
 for(let i=0;i<3;i++)ck("audit/appended/"+i,bs[parentBs.length+i]===pubBs[i]);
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
 ["old-count-supply",end.body.includes("supplied.2 count positive bounded walk eighteen")],
 ["whole-retained-first",end.body.includes("refine ⟨retained, ?_⟩")],
 ["same-old-endpoint",end.body.includes("have retained := seventeen_high_eighteen_kappa_zero_count_one_eight_prior_ten\n")],
 ["same-system",end.body.includes("have system := old.1.1.1")],
 ["same-A-room",end.body.includes("have lastA := incoming.1.1.2.2.1")&&end.body.includes("have room := lastA.2.1")],
 ["same-profile",end.body.includes("system (by omega) room known.1 exactEntry.2 qEight")],
 ["same-count-entry",end.body.includes("have exactEntry := known.2.2 countOne")],
 ["parent-at-first",norm(at.body).startsWith("KappaZeroCountOneEightPriorTenAt W P r u v q h p g s ∧")],
 ["conditional-Q8",at.body.includes("(q (s - 3) = 8 →")],
 ["retained-prior-ten",local.body.includes("have qTen := earlier.2 qEight")],
 ["actual-Q8-mode",local.body.includes("rcases earlier.1.2.2 with eightMode | seventeenMode")],
 ["V-cell",local.body.includes("actual_ng_cell W v (s - 4) av endV (by omega)")&&local.body.includes("vLow, vBack, qTen")],
 ["U-cell",local.body.includes("actual_ng_cell W u (s - 4) au endU (by omega)")&&local.body.includes("uLow, uBack, actualV.1")],
 ["R-cell",local.body.includes("actual_ng_cell W r (s - 4) ar endR (by omega)")&&local.body.includes("rLow, rBack, actualU.1")],
 ["actual-profile-parameter",local.body.includes("rcases profile with")&&local.body.includes("⟨t, tBound, aMiddle, aTwo, aOne, aCurrent, aNext")],
 ["A-middle-cell",local.body.includes("actual_growing_cell L a (s - 3) aa endA (by omega) (by omega)")],
 ["A-previous-cell",local.body.includes("actual_growing_cell L a (s - 4) aa endA (by omega) (by omega)")],
 ["off-nine-same-quotients",local.body.includes("nine previousALow previousABack")],
 ["matched-equation",local.body.includes("a (s - 4) + t = 8 + 9 * carry a (s - 3)")],
 ["compensated-equation",norm(local.body).includes("a (s - 5) + carry a (s - 4) + 5 = t + 10 * carry a (L - (s - 5))")],
 ["far-transition",local.body.includes("folded_carry_transition a L (s - 5) (by omega) aa.2.2.2.1")],
 ["both-far-quotients",local.body.includes("have actualFarLow := farCarry.1")&&local.body.includes("have actualFarBack := farCarry.2")],
 ["forced-t-four",local.body.includes("t = 4 ∧ a (s - 5) = 9 ∧ a (s - 4) = 13")],
 ["full-profile-rewritten",local.body.includes("rw [tFour] at aMiddle aTwo aOne aCurrent aNext")],
 ["full-back-profile-retained",local.body.includes("backAMiddle, backATwo, backAOne, backACurrent, backANext⟩")],
 ["no-FlatNine-caller",!local.header.includes("FlatNineAt")&&!end.header.slice(0,end.header.indexOf(" :")).includes("FlatNineAt")],
 ["count-cap-retained",data.body.includes("count ≤ 2 ∧")],
 ["original-five-guard-order",data.body.indexOf("carry r (i + 2 * count + 1) = 0 →")<data.body.indexOf("EighteenKappaZeroAProfileAt")],
 ["proof-core-compatible",!/\bby_contra\b/.test(P.scanLean(local.declaration))],
 ["same-root-contribution",S.dependency.status_at_construction==="PARENT_INDEPENDENT_PEER_PENDING_WITH_ROOT"&&T.contribution.root.includes("coupled")],
 ];
 for(const [id,p]of structure)ck("source-structure/"+id,p);
 const clauses=[
 "v (s - 4) = 14","carry v (s - 4) = 1","carry v (W - (s - 4)) = 1",
 "u (s - 4) = 6","carry u (s - 4) = 1","carry u (W - (s - 4)) = 0",
 "r (s - 4) = 3","carry r (s - 4) = 0","carry r (W - (s - 4)) = 0",
 "a (s - 5) = 9","a (s - 4) = 13","carry a (s - 5) = 0","carry a (s - 4) = 0","carry a (s - 3) = 1",
 "carry a (L - (s - 5)) = 1","carry a (L - (s - 4)) = 1",
 "a (s - 3) = 4 + 9 * carry a (s - 2)","a (s - 2) + 4 = 8 + 9 * carry a (s - 1)",
 "a (s - 1) = 4 + 9 * carry a s","a s + 4 = 4 + 9 * carry a (s + 1)","a (s + 1) = 8 + 9 * carry a (s + 2)",
 "carry a (L - (s - 3)) = carry a (s - 2)","carry a (L - (s - 2)) = carry a (s - 1)",
 "carry a (L - (s - 1)) = carry a s","carry a (L - s) = carry a (s + 1)","carry a (L - (s + 1)) = carry a (s + 2)"
 ];
 for(const [i,clause]of clauses.entries()){
  ck("result/complete-clause/"+i,norm(at.body).includes(norm(clause)));
  ck("local/same-clause/"+i,norm(local.type).includes(norm(clause)));
 }
 function replay(start,spans,reverse=false){
  for(const span of reverse?[...spans].reverse():spans){
   const from=reverse?span.after:span.before,to=reverse?span.before:span.after;
   if(start.split(from).length-1!==1)throw Error("Nonunique adapter span");
   start=start.replace(from,()=>to);
  }return start;
 }
 const pairs=[[oldData.declaration,data.declaration],[oldEnd.header,end.header],[oldEnd.body,end.body]];
 ck("inverse/three-adapters",V.adapters.length===3&&V.literal_adapter_sites===7);
 V.adapters.forEach((v,i)=>{
  ck("inverse/adapter-before/"+i,eq(v.before,H.ident(pairs[i][0])));
  ck("inverse/adapter-after/"+i,eq(v.after,H.ident(pairs[i][1])));
  ck("inverse/adapter-forward/"+i,replay(pairs[i][0],v.spans)===pairs[i][1]);
  ck("inverse/adapter-reverse/"+i,replay(pairs[i][1],v.spans,true)===pairs[i][0]);
 });
 ck("inverse/base",eq(V.before,H.ident("")));
 ck("inverse/selected",eq(V.after,H.ident(I.SOURCE)));
 ck("inverse/full-forward",V.forward.offset===0&&V.forward.delete===""&&V.forward.insert===I.SOURCE);
 ck("inverse/full-reverse",V.inverse.offset===0&&V.inverse.delete===I.SOURCE&&V.inverse.insert==="");
 ck("inverse/no-tree-change",has(V,"verified_tree_mutations")&&V.verified_tree_mutations===0);
 ck("supply/original17",S.original_inputs.arity===17&&S.original_inputs.header===end.header&&eq(S.original_inputs.args,end.args));
 ck("supply/private-header",S.private_supplier.arity===18&&S.private_supplier.header===local.header);
 ck("supply/no-new-input",has(S,"new_caller_inputs")&&S.new_caller_inputs===0);
 ck("supply/bindings",S.bindings.length===14);
 for(const [k,v]of Object.entries(S.preserved))ck("supply/preserved/"+k,v===true);
 for(const [k,v]of Object.entries(S.new_assumptions))ck("supply/no-new/"+k,v===false);
 ck("argument/topics",T.topic_count===29&&T.topics.length===29&&T.topics.every(x=>x.length===2));
 ck("argument/source",eq(T.source,H.ident(I.SOURCE)));
 ck("argument/root-contribution",T.contribution.root.includes("coupled")&&T.contribution.agent390.includes("Formalized"));
 ck("argument/remaining",eq(T.remaining,S.remaining)&&T.remaining.length===3);
 for(const role of ["API","SUPPLY","ARGUMENT"]){const r=JSON.parse(I[role]);for(const k of ["native","lean","host","provider","ref","enumeration"])ck("qualification/"+role+"/"+k,has(r.execution,k)&&r.execution[k]===0);}
 return{schema:"p196.kappa_zero_count_one_eight_a_thirteen.source_data_report.v1",status:"SOURCE_ONLY_UNCOMPILED",source:H.ident(I.SOURCE),public:H.ident(I.PUBLIC),full:H.ident(I.FULL),api:H.ident(I.API),input_count:Object.keys(M.inputs).length,contracts:{own:A.declarations.length,imported:A.used_contracts.length,total:all.length,imported_owners:new Set(A.used_contracts.map(d=>d.owner)).size},audit_counts:{public:pubCount,full:fullCount,parent:parentCount},mathematical_topics:T.topic_count,source_structure_checks:structure.length,total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,execution:{native:0,lean:0,host:0,provider:0,ref:0,enumeration:0}};
}
