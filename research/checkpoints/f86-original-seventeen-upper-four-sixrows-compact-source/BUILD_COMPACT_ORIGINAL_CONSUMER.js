function buildCompactOriginalConsumer(F,H){
 const C=JSON.parse(F["PUBLIC_COMPOSITION.json"]),T=JSON.parse(F["PUBLIC_TYPES.json"]),
 M=JSON.parse(F["EXACT_WITNESS_INTERFACE.json"]), records=[],out={};
 const norm=s=>s.replace(/\s+/g," ").trim(), count=(s,t)=>s.split(t).length-1;
 function outer(s){s=s.trim();while(s[0]==="("&&s.at(-1)===")"){let d=0,whole=true;for(let i=0;i<s.length;i++){d+=(s[i]==="(")-(s[i]===")");if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)break;s=s.slice(1,-1).trim();}return s;}
 function split(s,sep){let d=0,start=0,a=[];for(let i=0;i<s.length;i++){d+="([{".includes(s[i])-")]}".includes(s[i]);if(d===0&&s[i]===sep){a.push(s.slice(start,i).trim());start=i+1;}}a.push(s.slice(start).trim());return a;}
 function binders(h){let pos=0,a=[];while(pos<h.length){while(pos<h.length&&/\s/.test(h[pos]))pos++;if(h[pos]!=="(")break;let start=pos,d=0;do{d+=(h[pos]==="(")-(h[pos]===")");pos++;}while(d&&pos<h.length);const v=h.slice(start+1,pos-1),k=v.indexOf(":");for(const n of v.slice(0,k).trim().split(/\s+/))a.push([n,v.slice(k+1).trim()]);}return{args:a,telescope:h.slice(0,pos),body:h.slice(pos).trim()};}
 function ck(name,actual,expected=true){records.push({name,passed:H.canon(actual)===H.canon(expected),actual,expected});}
 function eq(name,a,b){records.push({name,passed:a===b,actual:H.fingerprint(a),expected:H.fingerprint(b)});}
 const originalCore=F["historical/Original17CheckedExitWitnessPorts.lean"],
 originalBridge=F["historical/Original17CheckedExitWitnessPortsLiteralBridge.lean"];
 const oldOpen="open DecimalDigits FoldedDecimal Lychrel196\n", newOpen="open P196.Actual196NongrowthAdjacency\n"+oldOpen;
 if(count(originalCore,oldOpen)!==1||count(originalBridge,oldOpen)!==1)throw Error("Namespace insertion is not unique");
 const core=originalCore.replace(oldOpen,newOpen),bridge=originalBridge.replace(oldOpen,newOpen);
 out["draft/Original17CheckedExitWitnessPorts.lean"]=core;
 out["draft/Original17CheckedExitWitnessPortsLiteralBridge.lean"]=bridge;
 const module="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveTenSeventeenOneUpperFourSixRowsSupport",
 endpoint="actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_ten_seventeen_one_upper_four_six_rows_support";
 const short=module.split(".").at(-1), witnessNS="P196.Research.Original17CheckedExitWitnessPorts";
 const opens=core.slice(core.indexOf("open P196.Actual196NongrowthAdjacency\n"),core.indexOf("private theorem row_bit"));
 const spec=M.original_witness_specification,capGuard=M.new_full_guarded_result;
 if(count(C.new_guarded_appendix,spec)!==1)throw Error("Full old witness is not a unique literal span");
 const compactLegacy=C.new_guarded_appendix.replace(spec,"PackedWitness t d a p L V W");
 const compactExtended=C.new_guarded_appendix.replace(spec,"ExtendedWitness t d a p L V W");
 const expandedExtended=C.new_guarded_appendix.replace(spec,"(("+spec+") ∧\n       "+capGuard+")");
 if(!T.full_type.startsWith(C.original_prefix)||!T.full_literal_type.startsWith(C.original_prefix))throw Error("Original boundary prefix differs");
 const sourceOldGoal=T.full_type.slice(C.original_prefix.length).trim();
 const literalOldGoal=T.full_literal_type.slice(C.original_prefix.length).trim();
 const literalGoal="(("+literalOldGoal+") ∧\n    "+expandedExtended+")";
 const sourceType=C.original_prefix+"    FullSixRowConclusion t d L";
 const literalType=C.original_prefix+"    "+literalGoal;
 const fullName=module+"."+endpoint;
 const parentArgs="t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree";
 const fiveArgs="hUfour hUfive hUseven hUeight hUnine";
 const guards="hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve hQ21ten hQ22seventeen";
 const localArgs="t d a p L V W hcan hcU hcT hcR hg h0 h1 h2 hpal hQ20twelve hQ21ten hQ22seventeen";
 let source="import Original17CheckedExitWitnessPorts\n\n/-! SOURCE_ONLY_UNCOMPILED. The original boundary is recovered directly from the\nchecked full151 endpoint and the exact witness extension. Failed 3629 is retained\nonly as a statement specification; it is not an imported dependency.\nThe named predicates are reducible abbreviations. Runtime improvement is untested. -/\n\nnamespace "+module+"\n"+opens+"open "+witnessNS+"\n\n";
 source+="abbrev Original151Conclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n"+C.parent_source_goal+"\n\n";
 source+="abbrev GuardedLegacyWitnessConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n"+compactLegacy+"\n\n";
 source+="abbrev GuardedExtendedWitnessConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n"+compactExtended+"\n\n";
 source+="abbrev RecoveredOriginalConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  Original151Conclusion t d L ∧ GuardedLegacyWitnessConclusion t d L\n\n";
 source+="abbrev FullSixRowConclusion (t : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  RecoveredOriginalConclusion t d L ∧ GuardedExtendedWitnessConclusion t d L\n\n";
 const proof=" := by\n  intro "+fiveArgs+"\n  have hPrevious : Original151Conclusion t d L :=\n    "+C.parent_endpoint+"\n      "+parentArgs+"\n      "+fiveArgs+"\n  have hExtended : GuardedExtendedWitnessConclusion t d L := by\n    intro "+guards+"\n    have hExisting := hPrevious.2 "+guards+"\n    clear hPrevious\n    obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hParent⟩ := hExisting\n    exact ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W,\n      same_parent_witness_extension\n        "+localArgs+" hParent⟩\n  have hLegacy : GuardedLegacyWitnessConclusion t d L := by\n    intro "+guards+"\n    obtain ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hBody⟩ :=\n      hExtended "+guards+"\n    exact ⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hBody.1⟩\n  exact ⟨⟨hPrevious, hLegacy⟩, hExtended⟩\n";
 source+="theorem "+endpoint+sourceType+proof+"\n#print axioms "+endpoint+"\nend "+module+"\n";
 let audit="import "+module+"\n\n"+opens+"open "+module+"\n\nnamespace P196.Research.Original17UpperFourSixRowsLiteralAudit\n\n";
 const iffHeader="\n    (t : Nat) (d : Nat → Nat) (L : Nat)\n    : FullSixRowConclusion t d L ↔\n      "+literalGoal;
 audit+="theorem full_quantified_exact_iff"+iffHeader+" := Iff.rfl\n\n";
 audit+="example"+literalType+" := by\n  intro "+fiveArgs+"\n  exact (full_quantified_exact_iff t d L).mp\n    ("+fullName+"\n      "+parentArgs+"\n      "+fiveArgs+")\n\n";
 audit+="#print axioms full_quantified_exact_iff\n#print axioms "+fullName+"\nend P196.Research.Original17UpperFourSixRowsLiteralAudit\n";
 out["draft/"+short+".lean.txt"]=source;out["draft/FullTypeAudit.lean.txt"]=audit;
 const oldParts=split(outer(sourceOldGoal),"∧"), literalParts=split(outer(literalOldGoal),"∧");
 ck("namespace.core.unique_old_open",count(originalCore,oldOpen),1);
 ck("namespace.bridge.unique_old_open",count(originalBridge,oldOpen),1);
 eq("namespace.core.exact_inverse",core.replace(newOpen,oldOpen),originalCore);
 eq("namespace.bridge.exact_inverse",bridge.replace(newOpen,oldOpen),originalBridge);
 ck("namespace.explicit_original_ancestor_in_each",[core,bridge,source,audit].map(x=>count(x,"open P196.Actual196NongrowthAdjacency\n")),[1,1,1,1]);
 eq("boundary.original_telescope",binders(sourceType).telescope,binders(T.full_type).telescope);
 ck("boundary.explicit_arguments",binders(sourceType).args.length,17);
 ck("boundary.caller_premises",binders(sourceType).args.length-3,14);
 ck("boundary.no_caller_hParent",binders(sourceType).args.some(x=>x[0]==="hParent"),false);
 ck("boundary.original_implications",split(binders(sourceType).body.slice(1),"→").length-1,5);
 eq("boundary.audit_prefix",literalType.slice(0,C.original_prefix.length),C.original_prefix);
 ck("boundary.audit_arguments",binders(literalType).args.length,17);
 ck("retention.old_source_conjunction_count",oldParts.length,2);
 eq("retention.original151_source_first",norm(outer(oldParts[0])),norm(outer(C.parent_source_goal)));
 eq("retention.old_branch_source_second",norm(outer(oldParts[1])),norm(outer(C.new_guarded_appendix)));
 ck("retention.old_literal_conjunction_count",literalParts.length,2);
 eq("retention.original151_literal_first",norm(outer(literalParts[0])),norm(outer(C.parent_literal_goal)));
 eq("retention.old_branch_literal_second",norm(outer(literalParts[1])),norm(outer(C.new_guarded_appendix)));
 eq("retention.entire_failed_spec_literal_first",norm(outer(split(outer(literalGoal),"∧")[0])),norm(outer(literalOldGoal)));
 eq("retention.legacy_body_exact_inverse",compactLegacy.replace("PackedWitness t d a p L V W",spec),C.new_guarded_appendix);
 eq("retention.extended_body_exact_inverse",compactExtended.replace("ExtendedWitness t d a p L V W",spec),C.new_guarded_appendix);
 ck("same_witness.compact_quantifiers",[compactLegacy,compactExtended].map(x=>count(x,"∃ (a p : Nat → Nat) (V W : Nat),")),[1,1]);
 ck("same_witness.single_checked_parent_call",count(proof,C.parent_endpoint),1);
 ck("same_witness.returned_parent_extraction",count(proof,"a, p, V, W, hParent⟩ := hExisting"),1);
 ck("same_witness.single_extension_call",count(proof,"same_parent_witness_extension\n"),1);
 ck("same_witness.complete20_call",count(proof,localArgs+" hParent"),1);
 ck("same_witness.legacy_projection",count(proof,"a, p, V, W, hBody.1⟩"),1);
 ck("same_witness.full_parent_retained",proof.endsWith("  exact ⟨⟨hPrevious, hLegacy⟩, hExtended⟩\n"));
 ck("guards.outer_nine",split(outer(compactExtended),"→").length-1,9);
 ck("guards.original_prefix_call",[count(proof,parentArgs),count(proof,fiveArgs)],[1,2]);
 ck("guards.inner_six_result",split(outer(capGuard),"→").length-1,6);
 ck("literal.iff_has_no_caller_hypotheses",binders(iffHeader).args.length,3);
 ck("literal.iff_term",count(audit," := Iff.rfl"),1);
 ck("literal.full_result_exact_occurrences",count(audit,literalGoal),2);
 ck("literal.full_actual_original17_application",count(audit,parentArgs+"\n      "+fiveArgs),1);
 ck("literal.axiom_query_iff",count(audit,"#print axioms full_quantified_exact_iff"),1);
 ck("literal.axiom_query_endpoint",count(audit,"#print axioms "+fullName),1);
 ck("source.axiom_query_endpoint",count(source,"#print axioms "+endpoint),1);
 ck("source.no_failed_import",!source.includes("import "+T.module));
 ck("source.exact_single_import",[...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Original17CheckedExitWitnessPorts"]);
 ck("source.no_new_private_proofs",[...source.matchAll(/^private theorem /gm)].length,0);
 ck("source.direct_checked151_call",proof.includes(C.parent_endpoint));
 ck("source.only_local_hParent",proof.includes("hParent⟩ := hExisting"));
 ck("qualification.uncompiled",source.includes("SOURCE_ONLY_UNCOMPILED"));
 ck("qualification.reducible_unproven_performance",source.includes("Runtime improvement is untested."));
 for(const [label,s]of[["core",core],["bridge",bridge],["consumer",source],["audit",audit]]){
  for(const token of ["sorry","admit","axiom"])ck(label+".no_unchecked_"+token,new RegExp("\\b"+token+"\\b").test(s.replaceAll("#print axioms","")),false);
  ck(label+".balanced_parentheses",Array.from(s).reduce((x,c)=>x+(c==="(")-(c===")"),0),0);
 }
 const correction={schema:1,status:"SOURCE_ONLY_NAMESPACE_LOOKUP_PRESERVATION",baseline:{commit:"ab92fea9e5b6534523ace59f863df9c048040c96",root:"research/checkpoints/f86-original-seventeen-checked-exit-witness-interface-source"},changes:[{file:"draft/Original17CheckedExitWitnessPorts.lean",before:H.fingerprint(originalCore),after:H.fingerprint(core),old:oldOpen,replacement:newOpen,occurrences:1},{file:"draft/Original17CheckedExitWitnessPortsLiteralBridge.lean",before:H.fingerprint(originalBridge),after:H.fingerprint(bridge),old:oldOpen,replacement:newOpen,occurrences:1}],reason:"Relocated exact private copies require explicit preservation of the original Actual196 ancestor namespace lookup. This is source-only scope preservation, not an observed compiler failure.",unchanged_proofs_types_and_imports:true,native_execution:false};
 const metadata={schema:1,status:"SOURCE_ONLY_UNCOMPILED",module,endpoint:fullName,source:{file:"draft/"+short+".lean.txt",...H.fingerprint(source)},audit:{file:"draft/FullTypeAudit.lean.txt",...H.fingerprint(audit)},core:{file:"draft/Original17CheckedExitWitnessPorts.lean",...H.fingerprint(core)},witness_literal_bridge:{file:"draft/Original17CheckedExitWitnessPortsLiteralBridge.lean",...H.fingerprint(bridge)},original_binders:17,original_premises:14,conclusion_implications:5,new_public_premises:[],source_type:sourceType,full_expanded_literal_type:literalType,original_telescope:binders(sourceType).telescope,source_proof:proof,quantified_equivalence_header:iffHeader,quantified_equivalence_term:"Iff.rfl",same_witnesses:["a","p","V","W"],old_specification_imported:false,old_specification_retained_first:true,checked151_derived_locally:true,helper_hParent_exposed_at_original_boundary:false,parent_endpoint:C.parent_endpoint,original151_source_goal:C.parent_source_goal,original151_literal_goal:C.parent_literal_goal,old_complete_source_goal:sourceOldGoal,old_complete_literal_goal:literalOldGoal,guarded_legacy_body:compactLegacy,guarded_extended_body:compactExtended,expanded_extended_body:expandedExtended,expanded_new_complete_goal:literalGoal,source_claim:M.source_claim,original153_cost:M.original153_cost,source_authorship:"Uniform source author; prior supplier authorship and static review involvement disclosed. No independent approval of this new source is asserted.",qualification:"Named predicates remain reducible abbreviations. Runtime improvement is an untested hypothesis. No current Lean compile, official replay, or literal audit has run.",P196:"UNDECIDED"};
 out["NAMESPACE_SCOPE_CORRECTION.json"]=JSON.stringify(correction,null,2)+"\n";
 out["CURRENT_ORIGINAL_BOUNDARY.json"]=JSON.stringify(metadata,null,2)+"\n";
 out["AUTHOR_CURRENT_STRUCTURAL_DATA.json"]=JSON.stringify({schema:1,status:records.every(x=>x.passed)?"PASS_SOURCE_STRUCTURAL_DATA_ONLY":"FAIL",total:records.length,passed:records.filter(x=>x.passed).length,failed:records.filter(x=>!x.passed).length,records,execution_scope:"Current source construction and exact text/interface bindings only; no Lean, historical suite, controller or originals."},null,2)+"\n";
 return{files:out,metadata,correction,records,failed:records.filter(x=>!x.passed)};
}
