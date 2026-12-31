/* Independent static composition/API review; pure V8; no Lean or proof-model execution. */
function checkComposition(input) {
 const pins={
  source:["ac226f47d62dc1b663cb2f0f9a2b59f560fa7d9c",10512],
  full:["ea37fd026e410d1e1fcdc69497fc38ae6dfce741",7001],
  imported:["14c4da28eaf1a7d7f8b50534d2cd886831c82958",336],
  plan:["c003f8b4a74e112b2bc9d86b4fac1f740965721f",540353],
  packet:["ac72a3a0ceb4bb9b6478c8ff6cd42eb216e80c18",4774],
  P:["d8078ebab3bf814a1587f8b88053fb543d2924b3",4967],
  R:["af655d0b5206008aecc6da4421c93cb7f6d7033f",17110],
  S:["2417f58c10f8d2da11d66f6ecbb54166e6fd1cdb",7406],
  foundation:["8a865176625283648a8a20dd2411ed77670eb0a2",218799],
  rootPlan:["653a0d5ec741a8c5470dc270e41245a184e15fd6",526583],
  basePlan:["8c8d9e68af52571b9cf81a71ed7697521f449e91",190954],
  coupledPlan:["42ee6091b84a7f2f3f893d10a502a50f2133474d",203612]
 };
 const checks=[],test=(id,pass)=>checks.push({id,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const norm=x=>(x.match(/[A-Za-z_][A-Za-z0-9_'.]*|\d+|[^\s]/gu)||[]).join("\u001f");
 for(const[k,[id,bytes]]of Object.entries(pins))test("input."+k+".bytes",unescape(encodeURIComponent(input[k])).length===bytes);
 const s=input.source,full=input.full,p=JSON.parse(input.plan),packet=JSON.parse(input.packet);
 const parents=["rootPlan","basePlan","coupledPlan"].map(k=>JSON.parse(input[k]));
 function block(body,name){
  const ds=[...body.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)],m=ds.find(x=>x[1]===name);
  if(!m)throw Error("Missing declaration "+name);
  let end=ds.find(x=>x.index>m.index)?.index;
  if(end===undefined)end=body.indexOf("\nend ",m.index);
  return body.slice(m.index,end<0?body.length:end).trim();
 }
 const def=(body,name)=>{const b=block(body,name);return b.slice(b.indexOf(":=")+2).trim();};
 const sig=(body,name)=>{const b=block(body,name);return b.slice(0,b.indexOf(":=")).replace(/^(?:private )?theorem\s+\w+\s*/,"").trim();};
 const oldPN="previous_five_nine_ten_fifteen_nine_nine_nongrowing_source",oldRN="previous_two_fourteen_fourteen_seventeen_nine_sixth",oldSN="actual_one_seven_seven_eight_nine_coupled_history";
 const newRN="two_fourteen_fourteen_seventeen_nine_resolved_of_history",newPN="actual_five_nine_ten_fifteen_nine_nine_seventh_history";
 const names=["NeutralSeventhResolvedAt","TwoFourteenFourteenSeventeenNineResolvedAt","FiveNineTenFifteenNineNineSeventhAt"];
 const bodies=names.map(n=>def(s,n)),oldPSig=sig(input.P,oldPN);
 const oldPBody=oldPSig.slice(oldPSig.indexOf("12≤n"));
 const oldRBody=def(input.R,"TwoFourteenFourteenSeventeenNineSixthEarlierAt");
 const oldSBody=def(input.S,"OneSevenSevenEightNineCoupledHistoryAt").replace(/\bv\b/g,"12");
 const tails=[
  "∧ (columnSum d n 6≤4 ∨ columnSum d n 6=9) ∧ columnSum e K 6≤14 ∧ (K=13 → columnSum e K 6=10 ∨ columnSum e K 6=12 ∨ columnSum e K 6=14)",
  "∧ (c=0 → a=0 → NeutralSeventhResolvedAt (t-1) n e)",
  "∧ TwoFourteenFourteenSeventeenNineResolvedAt (t-1) n c e"
 ];
 test("retention.S_entire_body_v12_same_existential",norm(bodies[0])===norm(oldSBody+" "+tails[0]));
 test("retention.R_entire_body_both_branches",norm(bodies[1])===norm(oldRBody+" "+tails[1]));
 test("retention.P_entire_body_all_ports",norm(bodies[2])===norm(oldPBody+" "+tails[2]));
 function auditBody(name,args){
  const marker=name+" "+args+" =",ix=full.indexOf(marker),start=full.indexOf("(",ix+marker.length);
  if(ix<0)throw Error("Missing expanded audit "+name);
  let depth=0,end=-1;
  for(let i=start;i<full.length;i++){if(full[i]==="(")depth++;if(full[i]===")"&&!--depth){end=i;break;}}
  return{body:full.slice(start+1,end),rfl:end>=0&&/^\s*:= rfl/.test(full.slice(end+1))};
 }
 names.forEach((n,i)=>{const a=auditBody(n,i===1?"t n c d":"t n d");test("audit.expanded."+n,a.rfl&&norm(a.body)===norm(bodies[i]));});
 const blocks={P:block(s,newPN),R:block(s,newRN),S:block(s,"resolved_neutral_history")},tupleFacts=[];
 for(const label of ["P","R","S"]){
  const b=blocks[label],before=b.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].split(",").map(x=>x.trim());
  const re=label==="R"?/refine ⟨([\s\S]*?)⟩/g:/exact ⟨([\s\S]*?)⟩/g,ms=[...b.matchAll(re)];
  const after=(label==="R"?ms[0]:ms.at(-1))[1].split(",").map(x=>x.trim());
  const expected=label==="P"?["resolved"]:label==="R"?["?_"]:["currentBound","sourceBound","centerBound"];
  test("tuple."+label+".old_entries_literal_order",before.every((x,i)=>after[i]===x)&&eq(after.slice(before.length),expected));
  tupleFacts.push({label,old_entries:before.length,new_entries:after.length,appended:after.slice(before.length)});
 }
 const header=x=>x.slice(0,x.indexOf(") :\n")+1);
 test("caller.only_original_room_can_head",norm(header(sig(s,newPN)))===norm(header(oldPSig)));
 const expectedR="(t n c : Nat) (d : Nat → Nat) (room : 6≤n) (cbit : c<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[2,14,14,17,9,4+5*c]) : TwoFourteenFourteenSeventeenNineSixthEarlierAt t n c d";
 const expectedS="(t n v : Nat) (d : Nat → Nat) (room : 6≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 6=[1,7,7,8,9,v]) : OneSevenSevenEightNineCoupledHistoryAt t n v d";
 test("api.baseline_full_signature",norm(sig(input.R,oldRN))===norm(expectedR));
 test("api.coupled_full_signature",norm(sig(input.S,oldSN))===norm(expectedS));
 const ci=input.foundation.indexOf("theorem carry_congr_upto"),carrySig=input.foundation.slice(ci,input.foundation.indexOf(":=",ci)).trim();
 test("api.carry_congr_upto_full_signature",norm(carrySig)===norm("theorem carry_congr_upto (q r : Nat → Nat) (L : Nat) (h : ∀ i, i < L → q i = r i) : ∀ i, i ≤ L → carry q i = carry r i"));
 test("api.carry_provider_selected",p.providers["P196.Foundations.LychrelDigitSums"].source.git_blob===pins.foundation[0]);
 const has=(b,t)=>norm(b).includes(norm(t)),occ=(b,n)=>(b.match(new RegExp("\\b"+n+"\\b","g"))||[]).length;
 test("call.root_once_same_current",occ(blocks.P,oldPN)===1&&has(blocks.P,oldPN+" t n d room can head"));
 test("call.baseline_once_same_P",occ(blocks.P,oldRN)===1&&has(blocks.P,oldRN+" (t-1) n c e (by omega) cbit canE source6"));
 test("call.helper_same_P_parent_far6",has(blocks.P,newRN+" (t-1) n c e earlier far6"));
 test("call.coupled_once_same_R",occ(blocks.R,oldSN)===1&&has(blocks.R,oldSN+" (t-1) n 12 e (by omega) canE headE"));
 test("guards.branch_c0_a0_only",has(blocks.R,"intro c0 a0")&&has(blocks.R,"simpa [a0] using prefix6")&&has(blocks.R,"have c1 := old.1 omega"));
 test("guards.low_and_far_from_original_R",has(blocks.R,"low6.trans bOne,high6.trans a0"));
 test("guards.next_far_transfer_exact_prefix_bound",has(blocks.R,"(carry_congr_upto (nextColumns (columnSum e n) n) (columnSum d n) n maps (n-6) (Nat.sub_le n 6)).trans parentFar6"));
 test("guards.existing_coupled_applied_to_all_ports",has(blocks.S,"coupled rfl zero low6 far6 nextFar6"));
 test("guards.resolved_helper_same_R",has(blocks.R,"resolved_neutral_history (t-1) n e")&&has(blocks.R,"zero currentLow6 currentFar6 nextFar6"));
 const pubs=[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),defs=[...s.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]);
 const ns="Direct196Overflow.BFiveNineTenFifteenNineNineSeventhCoupling";
 const endpointNames=pubs.map(n=>ns+"."+n),printNames=b=>[...b.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
 test("declarations.two_public_three_predicates",eq(pubs,[newRN,newPN])&&eq(defs,names));
 test("declarations.no_proof_escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(s));
 test("audit.full_and_imported_endpoint_queries",eq(printNames(full),endpointNames)&&eq(printNames(input.imported),endpointNames));
 const ex=[...full.matchAll(/^example\b/gm)].map(m=>m.index);
 test("audit.two_theorems_three_predicate_examples",ex.length===5);
 [newRN,newPN].forEach((n,i)=>{
  const b=full.slice(ex[i],ex[i+1]),as=b.slice(0,b.indexOf(":=")).replace(/^example\s*/,"").trim();
  test("audit.theorem_signature."+n,norm(as)===norm(sig(s,n)));
 });
 const t=p.targets[0],srcImports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 test("plan.target_source_audit_pins",p.targets.length===1&&t.source.git_blob===pins.source[0]&&t.source.bytes===pins.source[1]&&t.audit.git_blob===pins.full[0]&&t.audit.bytes===pins.full[1]&&t.imported_audit.git_blob===pins.imported[0]&&t.imported_audit.bytes===pins.imported[1]);
 test("plan.target_interfaces",eq(t.imports,srcImports)&&eq(t.theorem_endpoints,endpointNames)&&eq(t.definition_endpoints,names.map(n=>ns+"."+n))&&t.full_theorems===2&&t.predicate_bodies===3&&eq(p.stage_query_counts,[0,0,2,2]));
 test("plan.whole_153_qualified_literal",Object.keys(p.providers).length===153&&eq(p.providers,parents[0].providers));
 const inherited=[],annotated=[],expectedGraph={};
 parents.forEach((q,i)=>{
  for(const[m,r]of Object.entries(q.pending_providers))inherited.push({module:m,equal:eq(r,p.pending_providers[m])});
  const old=q.targets[0],now=p.pending_providers[old.module],added=Object.keys(now).filter(k=>!own(old,k));
  const originalsEqual=Object.keys(old).every(k=>eq(old[k],now[k]));
  const expectedAdded=i===0?["authority_status","original_source_plan","independent_source_peer"]:i===1?["authority_status","original_source_plan","author_packet"]:["authority_status","original_source_plan","author_packet","independent_source_peer"];
  annotated.push({module:old.module,original_fields_equal:originalsEqual,added_fields:added});
  test("plan.old_target"+i+".original_fields_literal",originalsEqual&&eq(added,expectedAdded)&&now.authority_status==="SOURCE_ONLY_UNCOMPILED"&&now.original_source_plan.git_blob===pins[["rootPlan","basePlan","coupledPlan"][i]][0]);
  for(const[m,a]of Object.entries(q.graph)){if(own(expectedGraph,m))test("plan.graph_overlap."+m,eq(expectedGraph[m],a));else expectedGraph[m]=a;}
 });
 test("plan.eight_inherited_pending_whole_equal",inherited.length===8&&inherited.every(r=>r.equal));
 expectedGraph[t.module]=srcImports;
 test("plan.exact_union_graph",eq(p.graph,expectedGraph));
 const pos=new Map(p.topological_order.map((m,i)=>[m,i])),g=p.graph,keys=Object.keys(g);
 test("plan.topological_order",pos.size===165&&p.topological_order.length===165&&keys.every(m=>pos.has(m)&&g[m].every(d=>!own(g,d)||pos.get(d)<pos.get(m))));
 const closure=new Set();function visit(m){if(closure.has(m))return;closure.add(m);for(const d of g[m])if(own(g,d))visit(d);}visit(t.module);
 const edgeCount=ms=>ms.reduce((n,m)=>n+g[m].filter(d=>own(g,d)).length,0);
 const counts={qualified:Object.keys(p.providers).length,pending:Object.keys(p.pending_providers).length,target:p.targets.length,nodes:keys.length,project_edges:edgeCount(keys),reachable_qualified:[...closure].filter(m=>own(p.providers,m)).length,reachable_pending:[...closure].filter(m=>own(p.pending_providers,m)).length,reachable_nodes:closure.size,reachable_project_edges:edgeCount([...closure])};
 test("plan.counts",eq(counts,{qualified:153,pending:11,target:1,nodes:165,project_edges:251,reachable_qualified:152,reachable_pending:11,reachable_nodes:164,reachable_project_edges:250}));
 test("plan.declared_minimum",p.node_count===165&&p.reachable_node_count===164&&p.project_import_edges===251&&p.minimal_closure.node_count===164&&p.minimal_closure.project_import_edges===250&&p.minimal_closure.provider_count===152&&p.minimal_closure.pending_provider_count===11&&p.minimal_target_closures[t.module].length===164&&p.minimal_target_closures[t.module].every(m=>closure.has(m)));
 test("plan.one_retained_unreachable",eq(keys.filter(m=>!closure.has(m)),["P196.Actual196FiveFamilyFinalFReuse"]));
 test("plan.all_pending_and_target_source_only",Object.values(p.pending_providers).concat(p.targets).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
 test("plan.no_low11",keys.every(m=>!m.startsWith("P196.Direct196Nongrowth."))&&Object.values(p.pending_providers).every(r=>!["30b254337ee06cd15ef9db83b78e62ed3fab3f10","7d4d5acc5f8ad0f60447c29dce4764ac7240c9ad"].includes(r.source.git_blob)));
 test("packet.exact_selected_target_and_plan",eq(packet.target,t)&&packet.selected_plan.git_blob===pins.plan[0]&&packet.selected_plan.bytes===pins.plan[1]);
 test("packet.source_only_no_native",packet.qualification.source_only===true&&packet.qualification.lean_run===false&&packet.qualification.native_actions===0);
 return{schema:"p196-actual59101599-distinct-composition-peer-check-v1",status:checks.every(c=>c.pass)?"PASS_STATIC_SOURCE_API_SOURCE_ONLY_UNCOMPILED":"FAIL",inputs:Object.entries(pins).map(([role,[git_blob,bytes]])=>({role,git_blob,bytes})),retention:{P:true,R:true,S_specialization:"v=12",comparison:"Lean lexical tokens; whitespace ignored; appended tails checked exactly"},tuple_retention:tupleFacts,counts,pending_metadata:{whole_equal_inherited_rows:inherited.length,annotated_old_targets:annotated},checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,actions:{native:0,object_payload_reads:0,parent_proof_replays:0,author_checker_replays:0,scalar_or_layer_enumeration:0,new_static_checker_runs:1}};
}
