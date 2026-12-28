function buildLengthFiveFourCutSource(){
const witness=load("N5AUDIT:json:summary06").witness;
const aliases=witness.aliasLinks,starts=[90,106,120,133],ends=[106,120,133,138];
const word=w=>"⟨["+w.pairs.join(", ")+"], "+(w.center===null?"none":"some "+w.center)+"⟩";
const branch=(i,n)=>i===n-1?"_":String(i);
const accepted=aliases.map((x,i)=>"  | "+branch(i,4)+" => "+word(x.acceptedWord)).join("\n");
const incoming=aliases.map((x,i)=>"  | "+branch(i,4)+" => "+word(x.physicalInput)).join("\n");
const tails=starts.map((s,i)=>"  | "+branch(i,4)+" => [\n"+witness.chain.slice(s,ends[i]).map(x=>"      "+word(x.output)).join(",\n")+"\n    ]").join("\n");
const negative=witness.chain.slice(138).map(x=>"    "+word(x.output)).join(",\n");
const ns="Agent104.DFASafety.NativeRefinements.LengthFive398FourCollisionObstruction0001";
const lean="import P196.FoldedDFAMonitor.NativeRefinements.Current398SixCollisionObstruction0001\n\n"+
"/-!\n# Four collision cuts from the saved length-five batch31 witness\n\n"+
"The saved numeric witness contains 142 physical rows and four logical alias\n"+
"boundaries at indices 106, 120, 133 and 138. Aliases are not physical steps.\n"+
"The first 90 rows are the exact already-certified SixCollision segment0 and\n"+
"are reused through its public forward/layout theorems. Only the remaining\n"+
"48 forward rows and four terminal negative rows occur in the new checks.\n\n"+
"Closed, Safe and acceptance of the supplied root word remain explicit.\n"+
"The inherited seed prefix is not proved again. No numeric-to-typed DFA\n"+
"correspondence, invariant existence, or P196 conclusion is asserted.\n"+
"All new declarations in this packet are UNCOMPILED.\n-/\n"+
"namespace "+ns+"\n"+
"open Agent107.FoldedTransducer Agent107.FoldedDFA\n"+
"open Agent104.DFASafety.FinitePrefixCertificate\n"+
"set_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 8000000\n\n"+
"def rootWord : Word := Current398SixCollisionObstruction0001.rootWord\n\n"+
"def acceptedWord (i : Fin 4) : Word :=\n  match i.val with\n"+accepted+"\n\n"+
"def incomingWord (i : Fin 4) : Word :=\n  match i.val with\n"+incoming+"\n\n"+
"/-- The first new segment starts after the accepted 90-edge supplier. -/\n"+
"def segmentStart (i : Fin 4) : Word :=\n  match i.val with\n"+
"  | 0 => Current398SixCollisionObstruction0001.acceptedWord 0\n"+
"  | 1 => incomingWord 0\n  | 2 => incomingWord 1\n  | _ => incomingWord 2\n\n"+
"def segmentTail (i : Fin 4) : List Word :=\n  match i.val with\n"+tails+"\n\n"+
"def negativeTail : List Word :=\n  [\n"+negative+"\n  ]\n\n"+
"/-- Exactly the 16 + 14 + 13 + 5 newly supplied forward rows. -/\n"+
"theorem forward_segments_checked :\n"+
"    ∀ i : Fin 4, checkForwardChain (segmentStart i) (segmentTail i) = true := by\n"+
"  decide +kernel\n\n"+
"/-- Center options are identical across each logical alias; the accepted\n"+
"side is a member of its exact preceding physical segment. -/\n"+
"theorem splice_layout_checked :\n"+
"    (∀ i : Fin 4, (acceptedWord i).center = (incomingWord i).center) ∧\n"+
"    (∀ i : Fin 4, acceptedWord i ∈ segmentStart i :: segmentTail i) := by\n"+
"  constructor <;> decide +kernel\n\n"+
"/-- Four new physical steps end at the direct-Bad word [4,6,4,7,7]/none. -/\n"+
"theorem negative_chain_checked :\n"+
"    checkBadChain (incomingWord 3) negativeTail = true := by\n"+
"  decide +kernel\n\n"+
"/-- A closed safe DFA accepting the explicit root must assign different\n"+
"acceptance values at some one of the four saved logical alias boundaries. -/\n"+
"theorem root_word_requires_acceptance_cut {N : Nat} (M : DFA N)\n"+
"    (hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord) :\n"+
"    ∃ i : Fin 4, M.accepts (acceptedWord i) ∧\n"+
"      ¬ M.accepts (incomingWord i) := by\n"+
"  letI (w : Word) : Decidable (M.accepts w) :=\n"+
"    inferInstanceAs (Decidable\n"+
"      (M.final (M.run M.start w.pairs) w.center = true))\n"+
"  have hprefix : M.accepts (segmentStart 0) :=\n"+
"    forwardChain_accepted M hc\n"+
"      (Current398SixCollisionObstruction0001.segmentStart 0)\n"+
"      (Current398SixCollisionObstruction0001.segmentTail 0)\n"+
"      (Current398SixCollisionObstruction0001.forward_segments_checked 0)\n"+
"      hroot (Current398SixCollisionObstruction0001.acceptedWord 0)\n"+
"      (Current398SixCollisionObstruction0001.splice_layout_checked.2 0)\n"+
"  let propagate : ∀ i : Fin 4, M.accepts (segmentStart i) →\n"+
"      M.accepts (acceptedWord i) :=\n"+
"    fun i ha =>\n"+
"      forwardChain_accepted M hc (segmentStart i) (segmentTail i)\n"+
"        (forward_segments_checked i) ha (acceptedWord i)\n"+
"        (splice_layout_checked.2 i)\n"+
"  have hnegative : ¬ M.accepts (incomingWord 3) :=\n"+
"    badChain_rejected M hc hs (incomingWord 3) negativeTail\n"+
"      negative_chain_checked\n"+
"  have ha0 : M.accepts (acceptedWord 0) := propagate 0 hprefix\n"+
"  exact\n"+
"    if hb0 : M.accepts (incomingWord 0) then\n"+
"      let ha1 : M.accepts (acceptedWord 1) := propagate 1 hb0\n"+
"      if hb1 : M.accepts (incomingWord 1) then\n"+
"        let ha2 : M.accepts (acceptedWord 2) := propagate 2 hb1\n"+
"        if hb2 : M.accepts (incomingWord 2) then\n"+
"          let ha3 : M.accepts (acceptedWord 3) := propagate 3 hb2\n"+
"          ⟨3, ha3, hnegative⟩\n"+
"        else ⟨2, ha2, hb2⟩\n"+
"      else ⟨1, ha1, hb1⟩\n"+
"    else ⟨0, ha0, hb0⟩\n\n"+
"/-- The acceptance cut forces a run-state inequality because the exact\n"+
"optional center is preserved at each of the four boundaries. -/\n"+
"theorem root_word_requires_state_separation {N : Nat} (M : DFA N)\n"+
"    (hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord) :\n"+
"    ∃ i : Fin 4,\n"+
"      M.run M.start (acceptedWord i).pairs ≠\n"+
"        M.run M.start (incomingWord i).pairs := by\n"+
"  obtain ⟨i, ha, hn⟩ := root_word_requires_acceptance_cut M hc hs hroot\n"+
"  refine ⟨i, ?_⟩\n"+
"  exact common_suffix_distinguishes M (acceptedWord i).pairs\n"+
"    (incomingWord i).pairs [] (acceptedWord i).center\n"+
"    (by simpa only [List.append_nil] using ha)\n"+
"    (by simpa only [List.append_nil, splice_layout_checked.1 i] using hn)\n\n"+
"#print axioms forward_segments_checked\n"+
"#print axioms splice_layout_checked\n"+
"#print axioms negative_chain_checked\n"+
"#print axioms root_word_requires_acceptance_cut\n"+
"#print axioms root_word_requires_state_separation\n"+
"end "+ns+"\n";
return {lean,segments:starts.map((s,i)=>({index:i,start_index:s,end_exclusive:ends[i],input:witness.chain[s].input,outputs:witness.chain.slice(s,ends[i]).map(x=>x.output)})),negative_tail:witness.chain.slice(138),aliases};
}
