/* New source/API/metadata checks only. No scalar enumeration, saved-cell replay, or Lean execution. */
function checkProjection(input) {
 const pins={source:["0e17c32edba68486517ad47ce50a2f2e87f2d83a",14218],full:["f6ae56be5576cf0f4398aa92d9816f387c37925c",7411],imported:["c6a21af4c42b282a39269d3acbc1e29d0406a19f",350],plan:["c6eea2fe9940f00b452bfb7d97a2a7dd13f0b383",542868],priorSource:["ac226f47d62dc1b663cb2f0f9a2b59f560fa7d9c",10512],priorPlan:["c003f8b4a74e112b2bc9d86b4fac1f740965721f",540353],foundation:["8a865176625283648a8a20dd2411ed77670eb0a2",218799]};
 const checks=[],test=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
 const norm=x=>(x.match(/[A-Za-z_][A-Za-z0-9_'.]*|\d+|[^\s]/gu)||[]).join("\u001f"),has=(a,b)=>norm(a).includes(norm(b));
 Object.entries(pins).forEach(([k,[id,bytes]])=>test("input."+k+".bytes",unescape(encodeURIComponent(input[k])).length===bytes));
 const s=input.source,o=input.priorSource,full=input.full,p=JSON.parse(input.plan),base=JSON.parse(input.priorPlan);
 function block(text,name){
  const ds=[...text.matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z0-9_]+)/gm)],m=ds.find(x=>x[1]===name);
  if(!m)throw Error("Missing "+name);
  const end=ds.find(x=>x.index>m.index)?.index??text.indexOf("\nend ",m.index);
  return text.slice(m.index,end<0?text.length:end).trim();
 }
 const def=(text,name)=>{const b=block(text,name);return b.slice(b.indexOf(":=")+2).trim();};
 const sig=(text,name)=>{const b=block(text,name);return b.slice(0,b.indexOf(":=")).replace(/^(?:private )?theorem\s+\w+\s*/,"").trim();};
 const oldNames=["NeutralSeventhResolvedAt","TwoFourteenFourteenSeventeenNineResolvedAt","FiveNineTenFifteenNineNineSeventhAt"];
 const newNames=["NeutralSeventhProjectionAt","TwoFourteenFourteenSeventeenNineSeventhProjectionAt","FiveNineTenFifteenNineNineSeventhProjectionAt"];
 const ob=oldNames.map(n=>def(o,n)),nb=newNames.map(n=>def(s,n));
 const tail="∧ 2≤columnSum currentDigits n 6 ∧ columnSum currentDigits n 6≤18 ∧ (columnSum currentDigits n 6=9 → columnSum e K 6=11 ∧ columnSum d n 6=1 ∧ columnSum parentDigits n 6=4 ∧ carry (columnSum d n) (n-7)=1 ∧ carry (columnSum parentDigits n) (n-7)=1)";
 const replacementR=[norm("NeutralSeventhResolvedAt (t-1) n e"),norm("NeutralSeventhProjectionAt (t-1) n e d currentDigits")];
 const replacementP=[norm("TwoFourteenFourteenSeventeenNineResolvedAt (t-1) n c e"),norm("TwoFourteenFourteenSeventeenNineSeventhProjectionAt (t-1) n c e d")];
 test("predicate.S_entire_old_body_plus_exact_tail",norm(nb[0])===norm(ob[0]+" "+tail));
 test("predicate.R_only_in_place_nested_strengthening",norm(nb[1])===norm(ob[1]).replace(...replacementR));
 test("predicate.P_only_in_place_nested_strengthening",norm(nb[2])===norm(ob[2]).replace(...replacementP));
 const exists=ob.map((b,i)=>({predicate:newNames[i],old:(b.match(/∃/g)||[]).length,new:(nb[i].match(/∃/g)||[]).length}));
 test("predicate.no_extra_existential_witness",exists.every(x=>x.old===x.new));
 const helperNames={S:"projected_neutral_history",R:"projected_parent_history",P:"five_nine_ten_fifteen_nine_nine_seventh_projection_of_history"};
 const hb=Object.fromEntries(Object.entries(helperNames).map(([k,n])=>[k,block(s,n)])),tuples=[];
 for(const role of ["S","R","P"]){
  const b=hb[role],before=b.match(/obtain ⟨([\s\S]*?)⟩ :=/)[1].split(",").map(x=>x.trim()),ms=[...b.matchAll(role==="R"?/refine ⟨([\s\S]*?)⟩/g:/exact ⟨([\s\S]*?)⟩/g)];
  const after=(role==="R"?ms[0]:ms.at(-1))[1].split(",").map(x=>x.trim()),prefix=role==="S"?before:before.slice(0,-1),tail=after.slice(prefix.length);
  test("tuple."+role+".ordered_retention",prefix.every((x,i)=>after[i]===x)&&eq(tail,role==="S"?["currentLower","currentUpper","nine"]:role==="R"?["?_"]:["projected"]));
  tuples.push({role,old:before.length,new:after.length,replaced:before.slice(prefix.length),appended_or_replacement:tail});
 }
 function audit(name,args){
  const marker=name+" "+args+" =",ix=full.indexOf(marker);if(ix<0)throw Error("Audit missing "+name);
  const start=full.indexOf("(",ix+marker.length);let dep=0,end=-1;
  for(let i=start;i<full.length;i++){if(full[i]==="(")dep++;if(full[i]===")"&&!--dep){end=i;break;}}
  return{body:full.slice(start+1,end),rfl:end>=0&&/^\s*:= rfl/.test(full.slice(end+1))};
 }
 newNames.forEach((n,i)=>{const a=audit(n,["t n d parentDigits currentDigits","t n c d currentDigits","t n d"][i]);test("audit.expanded."+n,a.rfl&&norm(a.body)===norm(nb[i]));});
 const api={
  carry_bounded:"(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1",
  folded_carry_transition:"(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
  folded_emission_no_overflow:"(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0) : nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
  canonical_admissible:"(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : Admissible L (columnSum d L)"
 };
 for(const[n,a]of Object.entries(api))test("api.full_signature."+n,norm(sig(input.foundation,n))===norm(a));
 const admissible="def Admissible (L : Nat) (q : Nat → Nat) : Prop := 0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)";
 test("api.Admissible_projection_structure",has(input.foundation,admissible));
 test("api.selected_foundation_identity",p.providers["P196.Foundations.LychrelDigitSums"].source.git_blob===pins.foundation[0]);
 const ports=block(s,"two_ng_actual_ports"),scalar=block(s,"two_ng_cell_values");
 const scalarSignature="(x r p v b z : Nat) (lower : 9≤x) (upper : x≤14) (reflected : r=x%10) (bbit : b≤1) (rHigh : 0=(r+b)/10) (first : p=(r+1)%10+(r+b)%10) (zbit : z≤1) (pHigh : 0=(p+z)/10) (second : v=p%10+(p+z)%10) : 2≤v ∧ v≤18 ∧ (v=9 → x=11 ∧ r=1 ∧ p=4 ∧ b=1 ∧ z=1)";
 test("scalar.exact_equation_contract",norm(sig(s,"two_ng_cell_values"))===norm(scalarSignature));
 test("scalar.neutral_and_small_case_partition",has(scalar,"have rCases : r=9 ∨ r≤4 := by omega")&&has(scalar,"rcases rCases with rNine | rSmall"));
 test("scalar.neutral_endpoint_proof_present",has(scalar,"have bZero : b=0 := by omega")&&has(scalar,"have pNine : p=9 := by omega")&&has(scalar,"have zZero : z=0 := by omega")&&has(scalar,"have vEighteen : v=18 := by omega"));
 test("scalar.small_case_linear_balances",has(scalar,"have firstBalance : p=2*r+1+b := by omega")&&has(scalar,"have pPositive : 1≤p := by omega")&&has(scalar,"have pPlusBound : p+z≤9 := by omega")&&has(scalar,"have secondBalance : v=2*p+z := by omega"));
 test("scalar.nine_tuple_exact",has(scalar,"exact ⟨xEleven,rOne,pFour,bOne,zOne⟩"));
 test("ports.width_and_reflected_index",has(ports,"have fit : 6<n := by omega")&&has(ports,"have index : n-1-6=n-7 := by omega"));
 for(const q of ["R","P"]){
  test("ports."+q+".physical_far7_bound",has(ports,"carry_bounded q"+q+" n ad"+q+".2.2.1 (n-7) (Nat.sub_le n 7)"));
  test("ports."+q+".reflected_transition",has(ports,"simpa only [far"+q+"6,index] using (folded_carry_transition q"+q+" n 6 fit ad"+q+".2.2.2.1).2"));
  test("ports."+q+".nongrowing_emission",has(ports,"folded_emission_no_overflow q"+q+" n 6 fit ad"+q+".2.2.2.1 zero"+q));
 }
 test("ports.scalar_call_uses_actual_carries",has(ports,"two_ng_cell_values x (qR 6) (qP 6) (qCurrent 6) (carry qR (n-7)) (carry qP (n-7)) lower upper reflected bbit rHigh first zbit pHigh second"));
 test("binding.S_seventh_projection_positions",has(hb.S,"obtain ⟨_wideCurrent,_wideK,lower7,_upper7,output7,_rest⟩ := seventh rfl"));
 test("binding.S_bounds_and_modulo_from_same_witness",has(hb.S,"two_ng_actual_ports (columnSum d n) (columnSum parentDigits n) (columnSum currentDigits n) n (columnSum e K 6) wide adR adP mapR mapP zeroR zeroP lowR6 farR6 lowP6 farP6 lower7 sourceBound output7"));
 test("binding.R_c0_a0_only",has(hb.R,"intro c0 a0")&&has(hb.R,"low6.trans bOne,high6.trans a0")&&has(hb.R,"have c1 := old.1 omega"));
 test("binding.R_parent_admissibility",has(hb.R,"have adP : Admissible n (columnSum d n) := canonical_admissible _ _ _ can"));
 test("binding.R_same_S_history_and_all_map_ports",has(hb.R,"projected_neutral_history (t-1) n e d currentDigits (neutral c0 a0) ad adP maps mapP zero zeroP rPorts.1 rPorts.2 (lowP6.trans c0) farP6"));
 test("binding.P_same_R_history",has(hb.P,"projected_parent_history (t-1) n c e d earlier maps zero low6 far6"));
 const wrapperName="actual_five_nine_ten_fifteen_nine_nine_seventh_projection",oldWrapperName="actual_five_nine_ten_fifteen_nine_nine_seventh_history",wrapper=block(s,wrapperName);
 const params=x=>x.slice(0,x.indexOf(") :\n")+1);
 test("caller.no_new_assumption",norm(params(sig(s,wrapperName)))===norm(params(sig(o,oldWrapperName))));
 test("caller.old_actual_once",((wrapper.match(new RegExp("\\b"+oldWrapperName+"\\b","g"))||[]).length===1)&&has(wrapper,"five_nine_ten_fifteen_nine_nine_seventh_projection_of_history t n d ("+oldWrapperName+" t n d room can head)"));
 const ns="Direct196Overflow.BFiveNineTenFifteenNineNineSeventhProjection",pubs=[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),defs=[...s.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]);
 const publicNames=[helperNames.P,wrapperName],endpoints=publicNames.map(n=>ns+"."+n),queries=text=>[...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1].trim());
 test("declarations.public_and_predicate_surface",eq(pubs,publicNames)&&eq(defs,newNames));
 test("declarations.no_proof_escape_or_private_alias",!/\b(?:sorry|admit|axiom|unsafe|native_decide|mkPrivateNameCore|run_elab)\b/.test(s));
 test("audits.exact_queries",eq(queries(full),endpoints)&&eq(queries(input.imported),endpoints));
 const ex=[...full.matchAll(/^example\b/gm)].map(m=>m.index);
 test("audits.two_endpoints_three_predicates",ex.length===5);
 publicNames.forEach((n,i)=>{const b=full.slice(ex[i],ex[i+1]),header=b.slice(0,b.indexOf(":=")).replace(/^example\s*/,"").trim();test("audits.signature."+n,norm(header)===norm(sig(s,n)));});
 const t=p.targets[0],oldTarget=base.targets[0],moved=p.pending_providers[oldTarget.module],imports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 test("plan.exact_target_and_audit_pins",p.targets.length===1&&t.source.git_blob===pins.source[0]&&t.source.bytes===pins.source[1]&&t.audit.git_blob===pins.full[0]&&t.audit.bytes===pins.full[1]&&t.imported_audit.git_blob===pins.imported[0]&&t.imported_audit.bytes===pins.imported[1]);
 test("plan.exact_interface_metadata",eq(t.imports,imports)&&eq(t.theorem_endpoints,endpoints)&&eq(t.definition_endpoints,newNames.map(n=>ns+"."+n))&&t.full_theorems===2&&t.predicate_bodies===3&&eq(p.stage_query_counts,[0,0,2,2]));
 test("plan.whole153_qualified_literal",Object.keys(p.providers).length===153&&eq(p.providers,base.providers));
 test("plan.whole11_pending_literal",Object.keys(base.pending_providers).length===11&&Object.entries(base.pending_providers).every(([m,r])=>eq(r,p.pending_providers[m])));
 test("plan.old_target_original_fields_literal",Object.keys(oldTarget).every(k=>eq(oldTarget[k],moved[k])));
 const added=Object.keys(moved).filter(k=>!own(oldTarget,k));
 test("plan.only_explicit_added_provenance",eq(added,["authority_status","original_source_plan","author_packet","independent_source_peer","peer_kind"])&&moved.authority_status==="SOURCE_ONLY_UNCOMPILED"&&moved.original_source_plan.git_blob===pins.priorPlan[0]&&moved.author_packet.git_blob==="235d022e39ad3ce0f323697ed70a31c76a889833"&&moved.independent_source_peer==="eac10d82257d2ed8d1dab7e21daaf82cdf946fe5");
 const g=p.graph,expected={...base.graph,[t.module]:imports};
 test("plan.exact_one_module_graph_extension",eq(g,expected));
 const keys=Object.keys(g),pos=new Map(p.topological_order.map((m,i)=>[m,i]));
 test("plan.topological_order",pos.size===166&&p.topological_order.length===166&&keys.every(m=>pos.has(m)&&g[m].every(d=>!own(g,d)||pos.get(d)<pos.get(m))));
 const closure=new Set();function visit(m){if(closure.has(m))return;closure.add(m);for(const d of g[m])if(own(g,d))visit(d);}visit(t.module);
 const edges=a=>a.reduce((n,m)=>n+g[m].filter(d=>own(g,d)).length,0);
 const counts={qualified:Object.keys(p.providers).length,pending:Object.keys(p.pending_providers).length,target:p.targets.length,nodes:keys.length,project_edges:edges(keys),reachable_qualified:[...closure].filter(m=>own(p.providers,m)).length,reachable_pending:[...closure].filter(m=>own(p.pending_providers,m)).length,reachable_nodes:closure.size,reachable_project_edges:edges([...closure])};
 test("plan.computed_counts",eq(counts,{qualified:153,pending:12,target:1,nodes:166,project_edges:252,reachable_qualified:152,reachable_pending:12,reachable_nodes:165,reachable_project_edges:251}));
 test("plan.declared_minimum",p.node_count===166&&p.project_import_edges===252&&p.reachable_node_count===165&&p.minimal_closure.node_count===165&&p.minimal_closure.project_import_edges===251&&p.minimal_closure.provider_count===152&&p.minimal_closure.pending_provider_count===12&&p.minimal_target_closures[t.module].length===165&&p.minimal_target_closures[t.module].every(m=>closure.has(m)));
 test("plan.retained_unreachable",eq(keys.filter(m=>!closure.has(m)),["P196.Actual196FiveFamilyFinalFReuse"]));
 test("plan.pending_target_states_unchanged",Object.values(p.pending_providers).concat(p.targets).every(r=>r.status==="SOURCE_ONLY_UNCOMPILED"&&r.object===null));
 test("plan.no_unresolved_low11",keys.every(m=>!m.startsWith("P196.Direct196Nongrowth.")));
 return{schema:"p196-actual59101599-seventh-projection-distinct-peer-v1",status:checks.every(c=>c.pass)?"PASS_STATIC_SOURCE_API_SOURCE_ONLY_UNCOMPILED":"FAIL",inputs:Object.entries(pins).map(([role,[git_blob,bytes]])=>({role,git_blob,bytes})),prior_peer:"eac10d82257d2ed8d1dab7e21daaf82cdf946fe5",saved_cells_reference_only:{code:"f792d0a36bb64b966b56fad931aab20d2e205d5a",results:"b25182858d29e08b17a5f1f11e1059390f2f49c6",executed:false,rows_revalidated:false},retention:{existential_counts:exists,tuples},counts,pending_move:{whole_equal_prior_pending:11,original_target_fields_equal:true,added_fields:added},checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,actions:{new_static_checker_runs:1,native:0,compiled_object_reads:0,saved_cell_replays:0,parent_proof_replays:0,scalar_or_layer_enumeration:0}};
}
