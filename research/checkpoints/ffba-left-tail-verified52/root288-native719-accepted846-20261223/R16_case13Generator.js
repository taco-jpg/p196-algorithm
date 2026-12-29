function emitClosingSavedPrefixCover(input){
  if(input.fixed_prefix.length>9 || input.fixed_prefix.length===0)throw Error("Fixed prefix must contain 1..9 target cells");
  const nodes=new Map(input.nodes.map(x=>[x.id,x.node]));
  const inherited=new Map(input.inherited_local_equations.map(x=>[x.id,x.name]));
  const facts=[],factByKey=new Map(),factForId=new Map(),plans=new Map(input.plans.map(p=>[p.name,p]));
  const list=a=>"["+a.join(",")+"]", triples=a=>"["+a.map(e=>"("+e.join(",")+")").join(",")+"]";
  const word=a=>a.length?"("+a.join("::")+"::tail)":"tail";
  for(const p of input.plans){
    const n=nodes.get(p.id),key=JSON.stringify([n[0][0],n[1],...n.slice(2,7)]);
    if(inherited.has(p.id)){factForId.set(p.id,inherited.get(p.id));factByKey.set(key,inherited.get(p.id));}
    else if(factByKey.has(key)){factForId.set(p.id,factByKey.get(key));}
    else{const name="local_edges_"+p.id;facts.push({id:p.id,name,node:n});factByKey.set(key,name);factForId.set(p.id,name);}
  }
  const namespace=input.namespace;
  let out=`import ${input.import_module}

/-! Empty terminal coverage from one recorded closing case.
The fixed target prefix is retained exactly and its later tail is arbitrary.
Recorded one-cell equations and accepted filtered-node steps carry the proof.
The saved source and image endpoint ports remain separate.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage ClosingOpeningSameWordPredecessor
open ClosingTailFiniteCover ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ${namespace}

`;
  const names=[];
  for(const f of facts){
    const n=f.node;names.push(f.name);
    out+=`theorem ${f.name} :\n    prefixPortTransitions ${n[0][0]} ${list(n[1])} ${n.slice(2,7).join(" ")}=${triples(n[7].map(e=>e.slice(0,3)))} := by\n  decide +kernel\n\n`;
  }
  const emitted=new Set();
  for(const p of input.plans){
    const n=nodes.get(p.id),ys=word(p.fixed_target_prefix.slice(1)),ps=n.slice(2,7).join(" ");
    names.push(p.name);
    const type=p.mode==="node"
      ?`FilteredNodeCoverage ${word(p.fixed_target_prefix)} [] ${ps} ${p.state} []`
      :`FilteredPrependCoverage ${p.previous} ${p.state} ${word(p.fixed_target_prefix)} [] ${ps} []`;
    out+=`theorem ${p.name} (tail : List Nat) :\n    ${type} := by\n`;
    const branches=n[7].map((e,j)=>{
      const rule=p.branches[j],child=nodes.get(e[4]),cp=child.slice(2,7),cps=cp.join(" "),a=e[0];
      if(rule.dependency){const d=plans.get(rule.dependency);if(!d||!emitted.has(d.name)||d.id!==e[4])throw Error("Invalid saved dependency "+p.name);}
      let body;
      if(p.mode==="node"){
        body=`change FilteredPrependCoverage ${a} ${p.state} ${ys} [] ${cps} []\n        exact `;
        if(rule.kind==="outside")body+=`filtered_prepend_outside ${a} ${p.state} ${ys} [] ${cps} (by decide)`;
        else if(rule.kind==="normal")body+=`filtered_prepend_normal ${a} ${p.state} ${ys} [] ${cps} [] (by decide) (${rule.dependency} tail)`;
        else if(rule.kind==="deficit_zero"){
          if(cp[2]!==0)throw Error("Deficit source endpoint is not zero");
          body+=`filtered_prepend_deficit_zero ${a} ${p.state} ${ys} [] ${cp[0]} ${cp[1]} ${cp[3]} ${cp[4]} (by decide)`;
        }else if(rule.kind==="excess")body+=`${rule.dependency} tail`;
        else throw Error("Unknown node proof rule "+rule.kind);
      }else{
        body=`change FilteredDoublePrependCoverage ${p.previous} ${a} ${p.state} ${ys} [] ${cps} []\n        exact `;
        if(rule.kind==="low")body+=`filtered_double_prepend_excess_low ${p.previous} ${a} ${p.state} ${ys} [] ${cps} [] (by decide) (by decide) (${rule.dependency} tail)`;
        else if(rule.kind==="high_one")body+=`filtered_double_prepend_excess_high_one ${p.previous} ${a} ${p.state} ${ys} [] ${cps} (by decide) (by decide) (by decide)`;
        else throw Error("Unknown prepend proof rule "+rule.kind);
      }
      return "(by\n        "+body+")";
    });
    let children="(by intro edge hEdge; cases hEdge)";
    for(let j=branches.length-1;j>=0;j--)children="(List.forall_mem_cons.mpr ⟨"+branches[j]+","+children+"⟩)";
    const cons=p.mode==="node"?`filtered_node_cons ${n[0][0]} ${ys} [] ${ps} ${p.state}`:`filtered_prepend_cons ${p.previous} ${n[0][0]} ${ys} [] ${ps} ${p.state}`;
    out+=`  exact ${cons} ${triples(n[7].map(e=>e.slice(0,3)))} (fun _ => []) ${factForId.get(p.id)}\n    ${children}\n\n`;
    emitted.add(p.name);
  }
  const prefix=word(input.fixed_prefix);
  const cover=input.cover_name;
  names.push(cover);
  out+=`theorem ${cover} (tail : List Nat) :\n    ClosingTerminalCover ${prefix} [] [] := by\n  exact closing_terminal_cover_of_filtered_roots ${prefix} [] [] []\n    (${input.root_covers[0]} tail) (${input.root_covers[1]} tail)\n\n`;
  const actual=input.actual_name;names.push(actual);
  out+=`theorem ${actual}\n    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (tail : List Nat)\n    (hWhole : ClosingOpeningWholeState Q B n)\n    (hLength : ${prefix}.length=10)\n    (hTake : (Q 1).take 10=${prefix}) :\n    False := by\n  apply closing_tail_rejected_by_terminal_finite_check Q B ${prefix} n\n    [] [] hWhole hLength hTake\n  · change ClosingTerminalCover (${input.fixed_prefix.join("::")}::tail.take ${9-input.fixed_prefix.length}) [] []\n    exact ${cover} (tail.take ${9-input.fixed_prefix.length})\n  · exact ${cover} tail\n  · unfold ClosingFinitePossible\n    cases decide ((ClosingActualOneRow Q).2.1=0 ∧\n      (ClosingActualOneRow Q).2.2=0) <;> rfl\n\n`;
  out+=`end ${namespace}\nend UniformCapLeftTailDynamics\n\n`;
  out+=names.map(n=>`#print axioms UniformCapLeftTailDynamics.${namespace}.${n}`).join("\n")+"\n";
  return {source:out,names,local_facts:facts.map(f=>({id:f.id,name:f.name})),fact_sources:[...factForId.entries()],bodies:names.length,audits:names.length};
}
