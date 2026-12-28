function buildLowerFourteenReturn(files,H) {
 const {declaration,literal}=new Function(files["ASSEMBLY_UTILS.js"])();
 const ps=files["reference/PARENT_SOURCE.lean"],pa=files["reference/PARENT_LITERAL_AUDIT.lean"];
 const pm=JSON.parse(files["reference/PARENT_SOURCE_CONSTRUCTION.json"]);
 const phase=JSON.parse(files["reference/PHASE_SOURCE_CONSTRUCTION.json"]);
 const PN="same_u26_nine_one_fourteen_lower_zero_exit_matched_fourteen";
 const N1="same_zero_exit_fourteen_lower_successor",N2="same_zero_exit_fourteen_lower_finite_return";
 const AN="same_u26_nine_one_fourteen_lower_zero_exit_lower_finite_return";
 const NS="P196.Research.LowerZeroExitLowerFiniteReturn";
 const pd=declaration(ps,PN),pl=declaration(pa,"literal_"+PN);
 const generics=[N1,N2].map(n=>[n,declaration(files["GENERIC_PROOFS.lean.txt"],n)]);
 function expand(text) {
  for(const [name,body]of [["ZeroNinePhase",phase.phase_body],["ZeroNineExit",phase.exit_body]]) {
   text=text.replace(new RegExp("\\b"+name+" A P U V W L (\\([^()]+\\)|[A-Za-z0-9_]+)","g"),(_,idx)=>"("+body.replace(/\bi\b/g,()=>idx)+")");
  }
  if(/\b(?:ZeroNinePhase|ZeroNineExit)\b/.test(text))throw new Error("Unexpanded phase predicate");
  return literal(text);
 }
 const matchedResult=pm.generic_interfaces.same_zero_exit_fourteen_matched_zero_successor.conclusion.replace(/\bi\b/g,"k");
 const lowerResult=generics[1][1].conclusion.replace(/\bi\b/g,"k").replace(/\bj\b/g,"r").replace(/\bbase\b/g,"nextBase");
 const extra="(41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →\n        ∃ k, j + 2 < k ∧ k < V ∧\n          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧\n          ZeroNineExit A P U V W L k ∧\n          (U k = 14 → Matched A V k 0 → "+matchedResult+") ∧\n          (U k = 14 → LowerMismatch A V k → "+lowerResult+"))";
 const extension=pm.new_witness_extension+" ∧\n        "+extra;
 const args=pd.args.join(" ");
 const actual=files["ACTUAL_PROOF.lean.txt"].replace("@PARENT_APPLICATION@","P196.Research.LowerZeroExitMatchedFourteen."+PN+" "+args);
 const header=ps.slice(0,ps.indexOf("private theorem row_bit")).replace("import LowerZeroNinePhaseExit\n","import LowerZeroExitMatchedFourteen\n").replace("namespace P196.Research.LowerZeroExitMatchedFourteen","namespace "+NS)+"open P196.Research.LowerZeroExitMatchedFourteen\n\n";
 const source=header+files["COPIED_PRIVATE_HELPERS.lean.txt"]+"\n"+files["NEW_PRIVATE_HELPERS.lean.txt"]+"\n"+files["GENERIC_PROOFS.lean.txt"]+"\ntheorem "+AN+pd.telescope+":\n    ("+pd.conclusion+") ∧\n    ("+extension+") := by\n"+actual+"\n#print axioms "+N1+"\n#print axioms "+N2+"\n#print axioms "+AN+"\nend "+NS+"\n";
 const auditHeader=pa.slice(0,pa.indexOf("theorem literal_same_zero_exit_fourteen_matched_zero_successor")).replace("import LowerZeroExitMatchedFourteen\n","import LowerZeroExitLowerFiniteReturn\n")+"open "+NS+"\n\n";
 let audit=auditHeader;
 for(const [name,d]of generics) audit+="theorem literal_"+name+expand(d.telescope)+":\n    "+expand(d.conclusion)+" := by\n  simpa only [ZeroNineExit, Matched, LowerMismatch] using ("+name+" "+d.args.join(" ")+")\n\n";
 audit+="theorem literal_"+AN+pd.telescope+":\n    ("+pl.conclusion+") ∧\n    ("+expand(extension)+") := by\n  simpa only [ZeroNinePhase, ZeroNineExit, Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n    ElevenZeroProfiles] using ("+AN+" "+args+")\n\n";
 for(const n of [N1,N2,AN])audit+="#print axioms literal_"+n+"\n";
 const interfaces=Object.fromEntries(generics.map(([name,d])=>[name,{telescope:d.telescope,conclusion:d.conclusion,args:d.args,literal_telescope:expand(d.telescope),literal_conclusion:expand(d.conclusion)}]));
 return {source,audit,metadata:{schema:1,status:"SOURCE_ONLY_UNCOMPILED",source:H.fingerprint(source),audit:H.fingerprint(audit),actual_arguments:pd.args,actual_telescope:pd.telescope,generic_interfaces:interfaces,parent_source_conclusion:pd.conclusion,parent_literal_conclusion:pl.conclusion,parent_witness_extension:pm.new_witness_extension,new_witness_extension:extension,new_literal_witness_extension:expand(extension),new_guarded_consequence:extra,same_selected_primary_j_base_run:true,same_secondary_k_and_matched_branch:true,new_return_r_after_same_k:true,strict_distance_decrease:"V - r < V - k",all_eight_guards_retained:true,entire_parent_retained:true,additional_actual_premises:[],actual_arguments_count:pd.args.length,copied_private_helpers:JSON.parse(files["PRIVATE_COPY_BINDINGS.json"]),lower_fourteen_terminal_exclusion_only:true,all_unselected_lower_mismatches_retained:true,other_zero_exits_17_and_18_retained:true,free_return_carry_bits_retained:true,low_C_premise_added:false,parent_candidate:"fc4795e743b39eddd12edf8faa616131723a95f8",parent_readback:"38715d4c56e62afbdb112fa8662e9eda0425ceba",parent_genuine_review:"7648be4ab7d3a18e2a7032f9888125421d649d8d",parent_genuine_readback:"5228a84c6dac8f89f96ff40dd77fa381011085e6",native_calls:0,old_suites_rerun:false,global_closure:false,P196:"UNDECIDED"}};
}
return {buildLowerFourteenReturn};
