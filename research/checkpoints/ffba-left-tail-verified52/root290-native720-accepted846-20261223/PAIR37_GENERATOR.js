function buildPair37Certificate(input) {
  const ns="ClosingSavedPairThirtySevenEndpointOne";
  const rows=input.nodes,byId=new Map(rows.map(x=>[x.id,x.node]));
  const word=input.query.Y,roots=input.query.long_roots;
  const nat=n=>{if(!Number.isSafeInteger(n)||n<0)throw Error("Non-natural saved literal");return String(n);};
  const list=a=>"["+a.map(nat).join(",")+"]";
  const triple=e=>"("+[e[0],e[1],e[2]].map(nat).join(",")+")";
  const row=e=>"("+list(e[0])+","+nat(e[1])+","+nat(e[2])+")";
  const rowList=a=>"["+a.map(row).join(",")+"]";
  const rowName=id=>"savedRows_"+nat(id),coverName=id=>"savedCover_"+nat(id),edgeName=id=>"savedEdges_"+nat(id);
  const args=n=>list(n[0])+" "+list(n[1])+" "+n.slice(2,7).map(nat).join(" ");
  const maps=n=>n[7].map(e=>"("+rowName(e[4])+".map (prependEndpoint "+nat(e[0])+"))");
  const union=xs=>xs.length?xs.join(" ++ "):"[]";
  function lift(j,n,h){if(n===1)return h;if(j===0)return "List.mem_append.mpr (Or.inl "+h+")";return "List.mem_append.mpr (Or.inr ("+lift(j-1,n-1,h)+"))";}
  const audit=[];
  let out=`import P196.UniformCapLeftTailDynamics.RootEightClosingOriginalEndpointFiniteCover
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedFilteredDAGCoverage

/-! Saved closing query37: a necessary original Q1 source endpoint.
Only recorded DAG transitions are used. The terminal cover retains both
closing endpoints, and the actual result preserves the complete parent.
Original query1043 endpoints6/7 are application evidence, not a theorem
premise or an asserted proof of an original-side finite cover.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingOriginalOneEndpointCompatibility ClosingOriginalEndpointFiniteCover
open ClosingTerminalFilteredCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ${ns}

def pair37Word : List Nat := ${list(word)}
def pair37TerminalRows : List EndpointRow := ${rowList(input.query.long_terminal_rows)}

`;
  for(const rec of rows){
    const id=rec.id,n=rec.node,edges=n[7],name=rowName(id);
    if(!n[0].length){
      out+=`def ${name} : List EndpointRow := [([],${nat(n[4])},${nat(n[5])})]

theorem ${coverName(id)} :
    PlainNodeCoverage ${args(n)} ${name} := by
  apply plain_node_nil ${list(n[1])} ${n.slice(2,7).map(nat).join(" ")} ${name}
  change ([],${nat(n[4])},${nat(n[5])})∈[([],${nat(n[4])},${nat(n[5])})]
  exact List.mem_cons.mpr (Or.inl rfl)

`;
      audit.push(coverName(id));continue;
    }
    for(const e of edges)if(!byId.has(e[4]))throw Error("Missing recorded child");
    const edgesText="["+edges.map(triple).join(",")+"]",items=maps(n);
    out+=`def ${name} : List EndpointRow := ${union(items)}

theorem ${edgeName(id)} :
    prefixPortTransitions ${nat(n[0][0])} ${list(n[1])} ${n.slice(2,7).map(nat).join(" ")}=${edgesText} := by
  decide

theorem ${coverName(id)} :
    PlainNodeCoverage ${args(n)} ${name} := by
  apply prefix_cons_cover_of_edges ${nat(n[0][0])} ${list(n[0].slice(1))} ${list(n[1])}
    ${n.slice(2,7).map(nat).join(" ")} ${edgesText}
    (fun row => row∈${name}) ${edgeName(id)}
  intro edge hEdge
`;
    audit.push(edgeName(id),coverName(id));
    if(!edges.length){out+="  cases hEdge\n\n";continue;}
    out+="  simp only [List.mem_cons,List.not_mem_nil,or_false] at hEdge\n";
    out+="  rcases hEdge with "+edges.map(()=>"rfl").join(" | ")+"\n";
    for(let j=0;j<edges.length;j++){
      const e=edges[j];
      out+=`  · intro row hRow
    have hChild : row∈${rowName(e[4])} := ${coverName(e[4])} row hRow
    have hLift : prependEndpoint ${nat(e[0])} row∈${rowName(e[4])}.map (prependEndpoint ${nat(e[0])}) :=
      List.mem_map.mpr ⟨row,hChild,rfl⟩
    change prependEndpoint ${nat(e[0])} row∈${union(items)}
    exact ${lift(j,edges.length,"hLift")}
`;
    }
    out+="\n";
  }
  out+=`def pair37RawRows : List EndpointRow :=
  ${rowName(roots[0])}++${rowName(roots[1])}

theorem pair37_saved_terminal_filter :
    pair37RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=pair37TerminalRows := by
  decide

theorem pair37_terminal_cover :
    ClosingTerminalCover pair37Word [] pair37TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows pair37Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts pair37Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts pair37Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈pair37RawRows := by
    change row∈${rowName(roots[0])}++${rowName(roots[1])}
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl (${coverName(roots[0])} row hZero))
    · exact List.mem_append.mpr (Or.inr (${coverName(roots[1])} row hOne))
  have hKeep : row∈pair37RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [pair37_saved_terminal_filter] at hKeep
  exact hKeep

theorem pair37_terminal_row_boundary
    (row : EndpointRow) (hRow : row∈pair37TerminalRows) :
    row.2.1=1 ∧ row.2.2=0 ∧ closingRowPad row+closingRowInlet row=10 := by
  simp only [pair37TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl <;> decide

theorem pair37_compatible_original_source_one
    (original row : EndpointRow)
    (hRow : row∈pair37TerminalRows)
    (hCompatible : closingOriginalEndpointPossible original row=true) :
    original.2.1=1 := by
  obtain ⟨_,hImage,hSum⟩ := pair37_terminal_row_boundary row hRow
  have hDecision : decide (ClosingOriginalEndpointCompatible original row)=true :=
    hCompatible
  have hProp : ClosingOriginalEndpointCompatible original row :=
    of_decide_eq_true hDecision
  exact hProp.2 (by omega)

theorem pair37_actual_source_endpoint_one
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=pair37Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  obtain ⟨hParent,_,_,_,_,row,_,hMember,_,_,hCompatible,_⟩ :=
    closing_ten_original_finite_witness Q B pair37Word n pair37TerminalRows
      hWhole (by decide) hTake pair37_terminal_cover
  have hOne := pair37_compatible_original_source_one
    (OriginalOneEndpoint Q 10) row hMember hCompatible
  exact ⟨hParent,hOne⟩

theorem pair37_actual_source_zero_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=pair37Word)
    (hSource : exitCarry ((Q 1).drop 10).reverse 0=0) :
    False := by
  have hOne := (pair37_actual_source_endpoint_one Q B n hWhole hTake).2
  have hImpossible : (0 : Nat)=1 := hSource.symm.trans hOne
  cases hImpossible

theorem pair37_actual_original_zero_row_impossible
    (Q : Nat → List Nat) (B : List Nat) (n s : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=pair37Word)
    (hOriginal : OriginalOneEndpoint Q 10=(pair37Word,0,s)) :
    False := by
  have hSource : exitCarry ((Q 1).drop 10).reverse 0=0 :=
    congrArg (fun row : EndpointRow => row.2.1) hOriginal
  exact pair37_actual_source_zero_impossible Q B n hWhole hTake hSource

`;
  audit.push("pair37_saved_terminal_filter","pair37_terminal_cover","pair37_terminal_row_boundary","pair37_compatible_original_source_one","pair37_actual_source_endpoint_one","pair37_actual_source_zero_impossible","pair37_actual_original_zero_row_impossible");
  out+="end "+ns+"\nend UniformCapLeftTailDynamics\n\n";
  out+=audit.map(n=>"#print axioms UniformCapLeftTailDynamics."+ns+"."+n).join("\n")+"\n";
  return {source:out,audits:audit,module:"P196.UniformCapLeftTailDynamics.RootEightClosingSavedPairThirtySevenEndpointOne",nodes:rows.length,local_equations:rows.filter(x=>x.node[0].length).length};
}
