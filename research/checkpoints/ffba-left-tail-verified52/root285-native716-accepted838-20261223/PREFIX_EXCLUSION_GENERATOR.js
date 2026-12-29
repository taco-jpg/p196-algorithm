// Saved-DAG proof generation only. No inverse/checker implementation or execution.
function planEmptyClosingSavedDAG(input){
 const nodes=new Map(input.nodes.map(x=>[x.id,x.node])),plan=new Map(),ordered=[],checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const key=(mode,id,b)=>mode+"_"+id+(mode==="o"?"":"_"+b);
 function need(mode,id,b){
  const k=key(mode,id,b);if(plan.has(k))return plan.get(k);
  const n=nodes.get(id);if(!n)throw Error("Missing saved node "+id);
  const R={key:k,mode,id,b:mode==="o"?null:b,branches:[],leaf:null};
  plan.set(k,R);
  if(!n[0].length){
   if(n[7].length)throw Error("Unexpected nil edges");
   R.leaf={r:n[4],s:n[5],rejects:mode==="e"&&n[4]===1};
   if(!R.leaf.rejects)throw Error("Unsupported nonempty leaf in empty-cover plan "+k);
   ordered.push(R);return R;
  }
  const unique=new Set();
  for(const edge of n[7]){
   const [a,r,s,g,child]=edge,c=nodes.get(child);if(!c)throw Error("Missing child "+child);
   if(!same(c[0],n[0].slice(1))||!same(c[1],n[1].slice(1)))throw Error("Word suffix mismatch "+id);
   if(g!==(a+n[2])%10+(a+r)%10)throw Error("Aligned coefficient mismatch "+id);
   const params=[Math.floor((a+n[2])/10),Math.floor((g+n[3])/10),r,s,(g+s)%10];
   if(!same(c.slice(2,7),params))throw Error("Child ports mismatch "+id);
   const edgeKey=JSON.stringify(edge.slice(0,3));if(unique.has(edgeKey))throw Error("Duplicate saved transition "+id);unique.add(edgeKey);
   const B={edge,child,kind:null,dependency:null};
   if(mode==="o"){B.kind="plain";B.dependency=need("o",child).key;}
   else if(mode==="f"){
    if(b<=a&&a<=b+9){B.kind="normal";B.dependency=need("f",child,a-b).key;}
    else if(!(b<=a+1&&a<=b+10))B.kind="outside";
    else if(a+1===b){if(c[4]===0)B.kind="deficit_zero";else{B.kind="escape";B.dependency=need("o",child).key;}}
    else if(a===b+10){B.kind="excess";B.dependency=need("e",child,b).key;}
    else throw Error("Unclassified proof case");
   }else{
    if(a<=8){B.kind="excess_low";B.dependency=need("f",child,a+1).key;}
    else if(Math.floor((a+c[4])/10)===1)B.kind="excess_high_one";
    else{B.kind="double_escape";B.dependency=need("o",child).key;}
   }
   R.branches.push(B);
  }
  ordered.push(R);return R;
 }
 const roots={short:input.query.short_roots.map(id=>need("f",id,1).key),long:input.query.long_roots.map(id=>need("f",id,1).key)};
 const equations=new Map();
 for(const R of ordered){
  const n=nodes.get(R.id);if(!n[0].length)continue;
  const args=[n[0][0],n[1],...n.slice(2,7)],edges=n[7].map(e=>e.slice(0,3)),k=JSON.stringify(args);
  if(equations.has(k)&&!same(equations.get(k).edges,edges))throw Error("Duplicate equation disagreement");
  if(!equations.has(k))equations.set(k,{name:"saved_edges_"+equations.size,args,edges,representative:R.id});
  R.equation=equations.get(k).name;
 }
 const byKind={};for(const R of ordered)for(const B of R.branches)byKind[B.kind]=(byKind[B.kind]??0)+1;
 return {roots,states:ordered,equations:[...equations.values()],counts:{node_states:ordered.length,distinct_nodes:new Set(ordered.map(x=>x.id)).size,local_equations:equations.size,branches:ordered.reduce((n,x)=>n+x.branches.length,0),rules:byKind,nil_cases:ordered.filter(x=>x.leaf).length,plain_states:ordered.filter(x=>x.mode==="o").length},qualifications:{only_saved_edges:true,local_arithmetic_used_only_to_select_existing_generic_lemmas:true,full_inverse_evaluations:0,full_checker_evaluations:0,raw_row_materializations:0}};
}

function emitNormalOutsideClosingPrefix(input,plan,queries){
 const N=new Map(input.nodes.map(x=>[x.id,x.node])),S=new Map(plan.states.map(x=>[x.key,x])),depth=new Map();
 function visit(k,d){if(depth.has(k)){if(depth.get(k)!==d)throw Error("Ambiguous depth");return;}depth.set(k,d);for(const b of S.get(k).branches)if(b.dependency)visit(b.dependency,d+1);}
 for(const k of [...plan.roots.short,...plan.roots.long])visit(k,0);
 if(plan.states.some(r=>r.mode!=="f"||r.leaf||r.branches.some(b=>!["normal","outside"].includes(b.kind))))throw Error("Proof template supports normal/outside rules only");
 const H=1+Math.max(...depth.values()),prefix=input.query.Y.slice(0,H);
 if(H>9)throw Error("No common proper short/long prefix");
 const A=x=>"["+x.join(",")+"]",T=x=>"("+x.join(",")+")",W=d=>d<H?"("+prefix.slice(d).join("::")+"::tail)":"tail";
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y),map=new Map(),names=new Map(),templates=[];
 for(const r of plan.states){
  const n=N.get(r.id),d=depth.get(r.key);
  if(!same(n[0].slice(0,H-d),prefix.slice(d)))throw Error("Prefix mismatch");
  const k=JSON.stringify([d,n[1],n.slice(2,7),r.b]);
  let t=map.get(k);if(!t){t={name:"empty_node_"+templates.length,d,b:r.b,node:n,equation:r.equation,reps:[],branches:null};map.set(k,t);templates.push(t);}
  t.reps.push(r.id);names.set(r.key,t.name);
 }
 for(const r of plan.states){
  const t=templates.find(t=>t.name===names.get(r.key)),branches=r.branches.map(b=>{
   const c=N.get(b.child),d=t.d+1;
   if(!same(c[0].slice(0,H-d),prefix.slice(d)))throw Error("Child prefix mismatch");
   return {edge:b.edge.slice(0,3),ports:c.slice(2,7),seed:c[1],kind:b.kind,dependency:b.dependency?names.get(b.dependency):null};
  });
  if(t.branches&&!same(t.branches,branches))throw Error("Shared branch mismatch");
  if(t.equation!==r.equation)throw Error("Shared equation mismatch");
  t.branches=branches;
 }
 for(const q of queries)if(q.Y.length!==10||!same(q.Y.slice(0,H),prefix))throw Error("Different query prefix");
 const ns="ClosingSavedTwelveEighteenSevenExclusion",module="P196.UniformCapLeftTailDynamics.RootEightClosingSavedTwelveEighteenSevenExclusion",audit=[],L=[
 "import P196.UniformCapLeftTailDynamics.RootEightClosingTerminalFilteredCoverage","",
 "/-! Empty closing coverage from seven saved one-cell equations.",
 "The remaining target suffix is arbitrary; both saved queries26/27 follow.",
 "No inverse or complete terminal checker is reduced by these proofs.",
 "SOURCE_ONLY_NATIVE_PENDING. -/",
 "namespace UniformCapLeftTailDynamics",
 "open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage",
 "open CarryAnnotatedFilteredDAGCoverage ClosingOpeningSameWordPredecessor",
 "open ClosingTailFiniteCover ClosingTerminalFilteredCoverage",
 "set_option autoImplicit false","set_option Elab.async false",
 "set_option maxRecDepth 10000","set_option maxHeartbeats 4000000",
 "namespace "+ns,""];
 for(const e of plan.equations){
  L.push("theorem "+e.name+" :","    prefixPortTransitions "+[e.args[0],A(e.args[1]),...e.args.slice(2)].join(" ")+"="+A(e.edges.map(T))+" := by","  decide +kernel","");audit.push(e.name);
 }
 for(const t of templates){
  const n=t.node,ca=W(t.d)+" "+A(n[1])+" "+n.slice(2,7).join(" "),ta=W(t.d+1)+" "+A(n[1])+" "+n.slice(2,7).join(" "),edges=A(t.branches.map(b=>T(b.edge)));
  let proof="(by intro edge hEdge; cases hEdge)";
  for(const b of [...t.branches].reverse()){
   const a=b.edge[0],ch=W(t.d+1)+" "+A(b.seed)+" "+b.ports.join(" ");
   const term=b.kind==="outside"?"filtered_prepend_outside "+a+" "+t.b+" "+ch+" (by decide)":
     "filtered_prepend_normal "+a+" "+t.b+" "+ch+" [] (by decide) ("+b.dependency+" tail)";
   const branch="(by\n        change FilteredPrependCoverage "+a+" "+t.b+" "+ch+" []\n        exact "+term+")";
   proof="(List.forall_mem_cons.mpr ⟨"+branch+","+proof+"⟩)";
  }
  L.push("theorem "+t.name+" (tail : List Nat) :","    FilteredNodeCoverage "+ca+" "+t.b+" [] := by",
   "  exact filtered_node_cons "+prefix[t.d]+" "+ta+" "+t.b+" "+edges+" (fun _ => []) "+t.equation,"    "+proof,"");audit.push(t.name);
 }
 const z=names.get(plan.roots.short[0]),o=names.get(plan.roots.short[1]);
 if(z!==names.get(plan.roots.long[0])||o!==names.get(plan.roots.long[1]))throw Error("Roots not shared");
 L.push("theorem closing_twelve_eighteen_seven_terminal_cover (tail : List Nat) :",
  "    ClosingTerminalCover "+W(0)+" [] [] := by",
  "  exact closing_terminal_cover_of_filtered_roots "+W(0)+" [] [] []",
  "    ("+z+" tail) ("+o+" tail)","",
  "theorem closing_twelve_eighteen_seven_actual_impossible",
  "    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (tail : List Nat)",
  "    (hWhole : ClosingOpeningWholeState Q B n)",
  "    (hLength : "+W(0)+".length=10)",
  "    (hTake : (Q 1).take 10="+W(0)+") :","    False := by",
  "  apply closing_tail_rejected_by_terminal_finite_check Q B "+W(0)+" n",
  "    [] [] hWhole hLength hTake",
  "  · change ClosingTerminalCover ("+prefix.join("::")+"::tail.take "+(9-H)+") [] []",
  "    exact closing_twelve_eighteen_seven_terminal_cover (tail.take "+(9-H)+")",
  "  · exact closing_twelve_eighteen_seven_terminal_cover tail",
  "  · unfold ClosingFinitePossible",
  "    cases decide ((ClosingActualOneRow Q).2.1=0 ∧",
  "      (ClosingActualOneRow Q).2.2=0) <;> rfl","");
 audit.push("closing_twelve_eighteen_seven_terminal_cover","closing_twelve_eighteen_seven_actual_impossible");
 for(const q of queries){
  const name="closing_saved_query"+q.index+"_actual_impossible";
  L.push("theorem "+name,"    (Q : Nat → List Nat) (B : List Nat) (n : Nat)",
   "    (hWhole : ClosingOpeningWholeState Q B n)","    (hTake : (Q 1).take 10="+A(q.Y)+") :","    False := by",
   "  exact closing_twelve_eighteen_seven_actual_impossible Q B n "+A(q.Y.slice(H)),
   "    hWhole (by decide) hTake","");audit.push(name);
 }
 L.push("end "+ns,"end UniformCapLeftTailDynamics","");
 for(const a of audit)L.push("#print axioms UniformCapLeftTailDynamics."+ns+"."+a);
 return {source:L.join("\n")+"\n",module,namespace:ns,audits:audit,templates,prefix,horizon:H,queries:queries.map(q=>({index:q.index,Y:q.Y})),
  counts:{one_cell_equations:plan.equations.length,shared_node_covers:templates.length,universal_root_cover:1,generic_actual_exclusion:1,query_applications:queries.length,bodies:audit.length,audits:audit.length}};
}

function generateClosingEmptyCertificate(input) {
  const plan = planEmptyClosingSavedDAG(input);
  return emitNormalOutsideClosingPrefix(input, plan, input.shared_queries);
}
