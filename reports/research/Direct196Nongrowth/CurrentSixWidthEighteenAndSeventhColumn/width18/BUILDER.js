function buildWidthEighteen(P,I){
 const parent=P.declaration(I.parent_source,"theorem actual196_older_third_four_nongrowing_history"),pa=P.declaration(I.parent_audit,"example");
 const groups=parent.groups.map(g=>"    "+g).join("\n"),extra="r = 6 → columnSum d L 5 = 14 → 18 ≤ L";
 const directGroups="    (t : Nat) (d : Nat → Nat) (L : Nat)\n    (hd : Canonical (orbit 196 t) d L)\n    (hL : 6 ≤ L)\n    (hCurrent : wordPrefix (columnSum d L) 6 = [1,7,15,11,6,14])";
 const directResult="18 ≤ L ∧\n    ∃ (c : Nat → Nat) (C : Nat),\n      Canonical (orbit 196 (t-5)) c C ∧ L = C+3 ∧\n      wordPrefix (columnSum c C) 5 = [4,14,2,16,8]";
 const openText="open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate\nopen P196.Direct196Nongrowth\nopen P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory\nopen P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail\nopen P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor\nopen P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory\nopen P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingEarlierChain\n";
 const imports="import P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory\nimport P196.Direct196Nongrowth.ActualElevenOlderThirdGrowingEarlierChain\nimport P196.Direct196Nongrowth.ActualElevenCurrentSixThirdOnly\n";
 const module="P196.Direct196Nongrowth.ActualElevenCurrentSixWidthEighteen";
 const preamble=imports+"\n/-!\nSOURCE_ONLY_UNCOMPILED.\nThe entire SAME-W actual24 parent is retained. The current-six condition\ncannot have width17. In the nongrowing branch, the width12/13 center\nidentities force Vcarry7=1, contradicting the retained odd S5 emission.\nIn the growing branch, SAME U has width10 and its columns at indices4 and5\ncontradict symmetry. No scalar orbit census or extra public guard is used.\n-/\nnamespace "+module+"\n"+openText+"set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const actualName="actual196_current_six_width_eighteen",directName="actual196_current_six_width_eighteen_direct";
 const result="("+parent.result+") ∧\n    ("+extra+")";
 const source=preamble+I.helpers+"theorem "+actualName+"\n"+groups+" :\n    "+result+" := by\n"+I.actual_proof+
 "\ntheorem "+directName+"\n"+directGroups+" :\n    "+directResult+" := by\n"+I.direct_prefix+I.direct_suffix+
 "\n#print axioms "+actualName+"\n#print axioms "+directName+"\nend "+module+"\n";
 const audit="import "+module+"\n\n"+openText+"open "+module+"\nset_option autoImplicit false\nset_option maxRecDepth 100000\n\n"+
 "#check @"+module+"."+actualName+"\n#print "+module+"."+actualName+"\n#print axioms "+module+"."+actualName+"\n\n"+
 "example\n"+groups+" :\n    ("+pa.result+") ∧\n    ("+extra+") := by\n  exact "+module+"."+actualName+" "+parent.args.join(" ")+"\n\n"+
 "#check @"+module+"."+directName+"\n#print "+module+"."+directName+"\n#print axioms "+module+"."+directName+"\n\n"+
 "example\n"+directGroups+" :\n    "+directResult+" := by\n  exact "+module+"."+directName+" t d L hd hL hCurrent\n";
 return{source,audit,parent,expanded_parent:pa,actual_name:actualName,direct_name:directName,actual_result:result,direct_result:directResult,extra};
}