/* Exact saved native22 literal Lean source generator. No solver or checker.
   Input numbers are already syntactically validated; the kernel checks the proof. */
function generateSources(core, rows, actions, mapping) {
  const ns = "Agent104.DFASafety.Native22Refutation";
  const options = "set_option Elab.async false\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n";
  const chunks = (a,n) => Array.from({length:Math.ceil(a.length/n)},(_,i)=>a.slice(i*n,(i+1)*n));
  const cnfBlocks = (values,prefix) => {
    const blocks=chunks(values,256),names=[];
    let text="";
    for(let i=0;i<blocks.length;i++) {
      const name=prefix+String(i).padStart(3,"0"); names.push(name);
      text+="def "+name+" : Std.Sat.CNF Nat := [\n"+
        blocks[i].map(c=>"  ["+c.map(x=>"("+String(Math.abs(x)-1)+", "+(x>0?"true":"false")+")").join(", ")+"]").join(",\n")+"\n]\n\n";
    }
    return {text,names};
  };
  const compact=cnfBlocks(core,"compactBlock");
  const original=cnfBlocks(rows.map(r=>r.literals),"selectedBlock");
  let data="import Std.Sat.CNF\n\n/-! Exact clauses of the saved native22 refutation.\n";
  data+="Query SHA256: 37663ca7961bf8a9ac5fd29608278004fa0cd2da7c6eb868a5b47961246b8372\n";
  data+="All CNF Nat variables are DIMACS variable IDs minus one. -/\nnamespace "+ns+"\n"+options+"\n";
  data+=compact.text+original.text;
  data+="def compactCore : Std.Sat.CNF Nat :=\n  List.flatten ["+compact.names.join(", ")+"]\n\n";
  data+="def selectedCore : Std.Sat.CNF Nat :=\n  List.flatten ["+original.names.join(", ")+"]\n\n";
  const maps=chunks(mapping.compact_variable_to_original_DIMACS,256),mapNames=[];
  for(let i=0;i<maps.length;i++) {
    const name="variableBlock"+String(i).padStart(3,"0");mapNames.push(name);
    data+="def "+name+" : List Nat := ["+maps[i].join(", ")+"]\n\n";
  }
  data+="def dimacsVariables : Array Nat :=\n  (List.flatten ["+mapNames.join(", ")+"]).toArray\n\n";
  data+="def originalVariable (v : Nat) : Nat :=\n  if h : v < dimacsVariables.size then dimacsVariables[v] - 1 else 0\n\n";
  const ids=chunks(mapping.initial_clause_ids,256),idNames=[];
  for(let i=0;i<ids.length;i++) {
    const name="clauseIdBlock"+String(i).padStart(3,"0");idNames.push(name);
    data+="def "+name+" : List Nat := ["+ids[i].join(", ")+"]\n\n";
  }
  data+="def originalClauseIds : Array Nat :=\n  (List.flatten ["+idNames.join(", ")+"]).toArray\n\nend "+ns+"\n";
  const actionText=a=>{
    if(a.kind==="del")return ".del #["+a.ids.join(", ")+"]";
    if(a.kind==="addEmpty")return ".addEmpty "+a.id+" #["+a.hints.join(", ")+"]";
    if(a.kind!=="addRup")throw Error("Unsupported actual action kind");
    return ".addRup "+a.id+" #["+a.clause.join(", ")+"] #["+a.hints.join(", ")+"]";
  };
  let trace="import Std.Tactic.BVDecide.LRAT.Actions\n\n/-! Every retained saved RUP addition and deletion, in exact order.\n";
  trace+="Rebased trace SHA256: 9223b267a2d1dcdabe02bb3c701346f66579d0ee0d92fad1ea7586a5100c44c1\n";
  trace+="The original proof is not re-solved or replaced. -/\nnamespace "+ns+"\n"+options+"\n";
  const actionBlocks=chunks(actions,256),actionNames=[];
  for(let i=0;i<actionBlocks.length;i++){
    const name="traceBlock"+String(i).padStart(3,"0");actionNames.push(name);
    trace+="def "+name+" : List Std.Tactic.BVDecide.LRAT.IntAction := [\n"+
      actionBlocks[i].map(a=>"  "+actionText(a)).join(",\n")+"\n]\n\n";
  }
  trace+="def certificate : Array Std.Tactic.BVDecide.LRAT.IntAction :=\n  (List.flatten ["+actionNames.join(", ")+"]).toArray\n\nend "+ns+"\n";
  const checked="import P196.FoldedDFAMonitor.Native22Refutation.CoreData\n"+
    "import P196.FoldedDFAMonitor.Native22Refutation.TraceData\n"+
    "import Std.Tactic.BVDecide.LRAT.Checker\n\n"+
    "/-! Kernel verification of the actual saved native22 refutation.\n"+
    "The original DFA-to-CNF semantic implication is a separate obligation.\n"+
    "No native_decide, ofReduceBool, external oracle, or custom axiom is used. -/\n"+
    "namespace "+ns+"\n"+options+"\n"+
    "theorem core_relabel_exact :\n"+
    "    compactCore.relabel originalVariable = selectedCore := by\n"+
    "  decide +kernel\n\n"+
    "theorem compactCore_checked :\n"+
    "    Std.Tactic.BVDecide.LRAT.check certificate compactCore = true := by\n"+
    "  decide +kernel\n\n"+
    "theorem compactCore_unsat : compactCore.Unsat :=\n"+
    "  Std.Tactic.BVDecide.LRAT.check_sound certificate compactCore compactCore_checked\n\n"+
    "theorem selectedCore_unsat : selectedCore.Unsat := by\n"+
    "  rw [← core_relabel_exact]\n"+
    "  exact Std.Sat.CNF.unsat_relabel originalVariable compactCore_unsat\n\n"+
    "#print axioms core_relabel_exact\n#print axioms compactCore_checked\n"+
    "#print axioms compactCore_unsat\n#print axioms selectedCore_unsat\nend "+ns+"\n";
  return {"CoreData.lean":data,"TraceData.lean":trace,"Checked.lean":checked};
}
if (typeof module !== "undefined") module.exports = { generateSources };
