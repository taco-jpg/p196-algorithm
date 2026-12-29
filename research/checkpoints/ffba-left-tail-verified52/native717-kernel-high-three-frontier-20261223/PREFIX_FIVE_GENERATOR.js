function emitClosingPrefixFamily(input){
 const nm=new Map(input.nodes.map(x=>[x.id,x.node]));
 const plans=new Map(input.plans.map(x=>[x.name,x]));
 const list=a=>"["+a.join(",")+"]";
 const triples=a=>"["+a.map(e=>"("+e.join(",")+")").join(",")+"]";
 const word=p=>p.length?"("+p.join("::")+"::tail)":"tail";
 const cond="\n    (hZero : FilteredNodeCoverage tail [] 0 1 1 0 1 0 [])\n    (hOne : FilteredNodeCoverage tail [] 0 1 1 1 2 0 [])";
 let out="import P196.UniformCapLeftTailDynamics.RootEightClosingTerminalFilteredCoverage\n\n/-! Empty closing covers from recorded one-cell equations in the first saved\nclosing chunk. The target suffix remains arbitrary. No inverse or complete\nterminal checker is a reduction goal. SOURCE_ONLY_NATIVE_PENDING. -/\nnamespace UniformCapLeftTailDynamics\nopen CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage\nopen CarryAnnotatedFilteredDAGCoverage ClosingOpeningSameWordPredecessor\nopen ClosingTailFiniteCover ClosingTerminalFilteredCoverage\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\nnamespace ClosingSavedThirteenEighteenTwelveFiveExclusion\n\n";
 const names=[];
 input.equations.forEach((e,k)=>{const name="saved_edges_"+k;names.push(name);out+="theorem "+name+" :\n    prefixPortTransitions "+e.y+" "+list(e.seed)+" "+e.params.join(" ")+"="+triples(e.edges)+" := by\n  decide +kernel\n\n";});
 for(const P of input.plans){
  const n=nm.get(P.id),k=input.equations.findIndex(e=>e.id===P.id),edges=n[7],ys=word(P.prefix.slice(1));
  if(k<0)throw Error("No recorded local equation");
  if(edges.length!==P.kinds.length)throw Error("Branch count differs from recorded node");
  names.push(P.name);
  out+="theorem "+P.name+" (tail : List Nat)"+(P.conditional?cond:"")+" :\n    FilteredNodeCoverage "+word(P.prefix)+" [] "+n.slice(2,7).join(" ")+" "+P.b+" [] := by\n";
  const branches=edges.map((e,j)=>{
   const c=nm.get(e[4]),a=e[0],params=c.slice(2,7).join(" ");
   if(!c)throw Error("Missing recorded child");
   let b="(by\n        change FilteredPrependCoverage "+a+" "+P.b+" "+ys+" [] "+params+" []\n        exact ";
   if(P.kinds[j]==="outside")b+="filtered_prepend_outside "+a+" "+P.b+" "+ys+" [] "+params+" (by decide)";
   else{
    const dep=P.deps[j],D=plans.get(dep);
    const term=dep==="hZero"||dep==="hOne"?dep:"("+dep+" tail"+(D?.conditional?" hZero hOne":"")+")";
    b+="filtered_prepend_normal "+a+" "+P.b+" "+ys+" [] "+params+" [] (by decide) "+term;
   }
   return b+")";
  });
  let h="(by intro edge hEdge; cases hEdge)";
  for(let j=branches.length-1;j>=0;j--)h="(List.forall_mem_cons.mpr ⟨"+branches[j]+","+h+"⟩)";
  out+="  exact filtered_node_cons "+P.prefix[0]+" "+ys+" [] "+n.slice(2,7).join(" ")+" "+P.b+" "+triples(edges.map(e=>e.slice(0,3)))+" (fun _ => []) saved_edges_"+k+"\n    "+h+"\n\n";
 }
 out+="theorem closing_thirteen_eighteen_twelve_five_cover\n    (tail : List Nat)"+cond+" :\n    ClosingTerminalCover (13::18::12::5::tail) [] [] := by\n  exact closing_terminal_cover_of_filtered_roots (13::18::12::5::tail) [] [] []\n    (thirteen_one_left tail) (thirteen_one_right tail hZero hOne)\n\n";
 names.push("closing_thirteen_eighteen_twelve_five_cover");
 out+="theorem closing_thirteen_eighteen_twelve_five_four_eight_terminal_cover\n    (d : Nat) (tail : List Nat) (hd : d=4 ∨ d=8) :\n    ClosingTerminalCover (13::18::12::5::d::tail) [] [] := by\n  rcases hd with rfl | rfl\n  · exact closing_thirteen_eighteen_twelve_five_cover (4::tail)\n      (four_zero_left tail) (four_zero_right tail)\n  · exact closing_thirteen_eighteen_twelve_five_cover (8::tail)\n      (eight_zero_left tail) (eight_zero_right tail)\n\n";
 names.push("closing_thirteen_eighteen_twelve_five_four_eight_terminal_cover");
 out+="theorem closing_thirteen_eighteen_twelve_five_four_eight_actual_impossible\n    (Q : Nat → List Nat) (B : List Nat) (n d : Nat) (tail : List Nat)\n    (hWhole : ClosingOpeningWholeState Q B n)\n    (hd : d=4 ∨ d=8)\n    (hLength : (13::18::12::5::d::tail).length=10)\n    (hTake : (Q 1).take 10=(13::18::12::5::d::tail)) :\n    False := by\n  apply closing_tail_rejected_by_terminal_finite_check Q B (13::18::12::5::d::tail) n\n    [] [] hWhole hLength hTake\n  · change ClosingTerminalCover (13::18::12::5::d::tail.take 4) [] []\n    exact closing_thirteen_eighteen_twelve_five_four_eight_terminal_cover d (tail.take 4) hd\n  · exact closing_thirteen_eighteen_twelve_five_four_eight_terminal_cover d tail hd\n  · unfold ClosingFinitePossible\n    cases decide ((ClosingActualOneRow Q).2.1=0 ∧\n      (ClosingActualOneRow Q).2.2=0) <;> rfl\n\n";
 names.push("closing_thirteen_eighteen_twelve_five_four_eight_actual_impossible");
 out+="end ClosingSavedThirteenEighteenTwelveFiveExclusion\nend UniformCapLeftTailDynamics\n\n";
 out+=names.map(n=>"#print axioms UniformCapLeftTailDynamics.ClosingSavedThirteenEighteenTwelveFiveExclusion."+n).join("\n")+"\n";
 return {source:out,bodies:names.length,audits:names.length,names};
}