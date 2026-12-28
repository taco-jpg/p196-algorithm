function buildMatchedZeroFourteen(files,H){
 const {declaration,literal}=new Function(files["ASSEMBLY_UTILS.js"])();
 const ps=files["reference/PARENT_SOURCE.lean"],pa=files["reference/PARENT_LITERAL_AUDIT.lean"],pm=JSON.parse(files["reference/PARENT_SOURCE_CONSTRUCTION.json"]);
 const PN="same_u26_nine_one_fourteen_lower_zero_nine_phase_first_exit";
 const GN="same_zero_exit_fourteen_matched_zero_successor";
 const AN="same_u26_nine_one_fourteen_lower_zero_exit_matched_fourteen";
 const NS="P196.Research.LowerZeroExitMatchedFourteen";
 const pd=declaration(ps,PN),pl=declaration(pa,"literal_"+PN),gd=declaration(files["GENERIC_PROOF.lean.txt"],GN);
 function expand(text){
  for(const [name,body]of [["ZeroNinePhase",pm.phase_body],["ZeroNineExit",pm.exit_body]]){
   text=text.replace(new RegExp("\\b"+name+" A P U V W L (\\([^()]+\\)|[A-Za-z0-9_]+)","g"),(_,idx)=>"("+body.replace(/\bi\b/g,()=>idx)+")");
  }
  if(/\b(?:ZeroNinePhase|ZeroNineExit)\b/.test(text))throw new Error("Unexpanded phase predicate");
  return literal(text);
 }
 const resultAtK=gd.conclusion.replace(/\bi\b/g,"k");
 const extra="(41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →\n        ∃ k, j + 2 < k ∧ k < V ∧\n          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧\n          ZeroNineExit A P U V W L k ∧\n          (U k = 14 → Matched A V k 0 →\n            "+resultAtK+"))";
 const extension=pm.new_witness_extension+" ∧\n        "+extra;
 const args=pd.args.join(" ");
 const application="P196.Research.LowerZeroNinePhaseExit."+PN+" "+args;
 const actualBody=files["ACTUAL_PROOF.lean.txt"].replace("@PARENT_APPLICATION@",application);
 const header=ps.slice(0,ps.indexOf("private theorem row_bit")).replace("import LowerFourReturnSuccessor\n","import LowerZeroNinePhaseExit\n").replace("namespace P196.Research.LowerZeroNinePhaseExit","namespace "+NS)+"open P196.Research.LowerZeroNinePhaseExit\n\n";
 const copied=pm.copied_private_helpers.whole_source_span;
 const source=header+copied+files["NEW_SCALAR_HELPERS.lean.txt"]+"\n"+files["GENERIC_PROOF.lean.txt"]+"\ntheorem "+AN+pd.telescope+":\n    ("+pd.conclusion+") ∧\n    ("+extension+") := by\n"+actualBody+"\n#print axioms "+GN+"\n#print axioms "+AN+"\nend "+NS+"\n";
 const auditHeader=pa.slice(0,pa.indexOf("theorem literal_same_zero_nine_phase_successor")).replace("import LowerZeroNinePhaseExit\n","import LowerZeroExitMatchedFourteen\n")+"open "+NS+"\n\n";
 let audit=auditHeader+"theorem literal_"+GN+expand(gd.telescope)+":\n    "+expand(gd.conclusion)+" := by\n  simpa only [ZeroNineExit, Matched, LowerMismatch] using ("+GN+" "+gd.args.join(" ")+")\n\n";
 audit+="theorem literal_"+AN+pd.telescope+":\n    ("+pl.conclusion+") ∧\n    ("+expand(extension)+") := by\n";
 audit+="  simpa only [ZeroNinePhase, ZeroNineExit, Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n    ElevenZeroProfiles] using ("+AN+" "+args+")\n\n";
 audit+="#print axioms literal_"+GN+"\n#print axioms literal_"+AN+"\n";
 const metadata={schema:1,status:"SOURCE_ONLY_UNCOMPILED",source:H.fingerprint(source),audit:H.fingerprint(audit),actual_arguments:pd.args,actual_telescope:pd.telescope,generic_interfaces:{[GN]:{telescope:gd.telescope,args:gd.args,conclusion:gd.conclusion,literal_telescope:expand(gd.telescope),literal_conclusion:expand(gd.conclusion)}},parent_source_conclusion:pd.conclusion,parent_literal_conclusion:pl.conclusion,parent_witness_extension:pm.new_witness_extension,new_witness_extension:extension,new_literal_witness_extension:expand(extension),new_guarded_consequence:extra,copied_private_helpers:pm.copied_private_helpers,same_selected_j_base_run:true,same_secondary_k_phase_run:true,all_eight_guards_retained:true,entire_parent_retained:true,additional_public_premises:[],generic_arguments:gd.args.length,actual_arguments_count:pd.args.length,base_zero_branch_condition_is_returned_guard:true,lower_mismatch_alternative_retained:true,low_C_premise_added:false,parent_candidate:"bf15c121dbbfbaea90b0cfe421271c4b2896370e",parent_readback:"cd6ac58c4cef8b9278eb4f1a03e3cf18917291ae",parent_review_pending:true,native_calls:0,old_suites_rerun:false,global_closure:false,P196:"UNDECIDED"};
 return {source,audit,metadata};
}
return {buildMatchedZeroFourteen};