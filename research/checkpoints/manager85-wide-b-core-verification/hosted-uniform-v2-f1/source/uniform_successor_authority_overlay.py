"""Exact inactive181 authority overlay over the unchanged genuine97 DATA assembly."""
import copy,json
from pathlib import Path
LEGACY_GATE_SHA='01e757018277fc07108639daa44fcd5e564f9ac4f1ebcc7a62cf8fad372a2971'
LEGACY_AUTHORITY_SHA='4462e59603a29c119d5ffea482076d337dd9ad6f364a38a12f8fd7c4fd0ad1cf'
BASE97_SHA='2db9828b26361b62ddcdcfe86b8d08a259909b27a1ad87abe1b07b48b903bb15'
SUCCESSOR_GATE_SHA='9d00afd5b97ec133ecdb437507cee82625444fd157cbafca094748d6ac222e91'
SUCCESSOR_AUTHORITY_SHA='a6ec5f39053caeef661934a74edd7aa4d38ca020b576d1f373fb56c0a06f9e67'
HISTORICAL_ALLOCATION_SHA='2c52cf51e7fd99754ab5c6f206df93e8d820593068cf35f3c43cb6ea999fedf4'
ORIGINAL_SCOPE_SHA='0aaa44540ed6a73fbd5266570eece586178d2af122e8ebb69d1deb1cdc74acae'
SCOPE_SHA='48c2bfb49f09913fc6829edaca5e80dc995aff8a564176b36e6c2af00928508e'
REPAIR_SOURCE_PATH='sources/P196Research82.BWideCFourGrammarTerminal.lean.txt'
REPAIR_SOURCE_UTF8="import P196.Direct196Overflow.ZeroGapBSecond\n\n/-!\nSOURCE_ONLY_UNCOMPILED. Uniform grammar residue/terminal-carry certificate.\nThe proof is induction on arbitrary m. No numerical solver result or finite\ngap-length census is used. This module imports the accepted grammar only.\nIt does not claim actual196 exclusion or native verification.\n-/\nnamespace P196Research82.BWideCFourGrammarTerminal\n\nopen Direct196Overflow.ZeroGapBSecond\n\nset_option autoImplicit false\nset_option Elab.async false\n\ndef statePotential : State → Nat\n  | .s00 => 0\n  | .s01 => 4\n  | .s11 => 0\n  | .s10 => 5\n\ndef terminalCarry : State → Nat\n  | .s00 | .s01 => 1\n  | .s11 | .s10 => 0\n\ndef scanCarry : List Nat → Nat → Nat\n  | [], c => c\n  | a :: w, c => scanCarry w ((a+c)/10)\n\nprivate theorem sum_append_nat (a b : List Nat) :\n    (a ++ b).sum = a.sum + b.sum := by\n  induction a with\n  | nil => simp\n  | cons x xs ih =>\n      simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]\n\nprivate theorem edge_weight_and_low (s t : State) (a : Nat)\n    (he : (a,t) ∈ edges s) :\n    (∃ k : Nat, a + statePotential s = statePotential t + 9*k) ∧\n    (a + low s) / 10 = low t := by\n  cases s with\n  | s00 =>\n      simp [edges] at he\n      rcases he with ⟨rfl,rfl⟩\n      exact ⟨⟨0,by decide⟩,by decide⟩\n  | s01 =>\n      simp [edges] at he\n      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩\n      · exact ⟨⟨1,by decide⟩,by decide⟩\n      · exact ⟨⟨2,by decide⟩,by decide⟩\n  | s11 =>\n      simp [edges] at he\n      rcases he with ⟨rfl,rfl⟩\n      exact ⟨⟨1,by decide⟩,by decide⟩\n  | s10 =>\n      simp [edges] at he\n      rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩\n      · exact ⟨⟨1,by decide⟩,by decide⟩\n      · exact ⟨⟨1,by decide⟩,by decide⟩\n\nprivate theorem suffix_final_carry (s : State) :\n    scanCarry (suffix s) (low s) = terminalCarry s := by\n  cases s <;> decide\n\n/-- A witness for the actual terminal state of the original length-m language. -/\ntheorem language_terminal_certificate (m : Nat) (s : State) (w : List Nat)\n    (hw : w ∈ language m s) :\n    ∃ (z : State) (p : List Nat) (k : Nat),\n      w = p ++ suffix z ∧ p.length = m ∧\n      p.sum + statePotential s = statePotential z + 9*k ∧\n      scanCarry w (low s) = terminalCarry z := by\n  induction m generalizing s w with\n  | zero =>\n      change w ∈ [suffix s] at hw\n      have he := List.mem_singleton.mp hw\n      subst w\n      refine ⟨s,[],0,?_,rfl,?_,suffix_final_carry s⟩\n      · rfl\n      · simp\n  | succ m ih =>\n      change w ∈ (edges s).flatMap (fun e =>\n        (language m e.2).map (fun v => e.1 :: v)) at hw\n      obtain ⟨e,he,hw⟩ := List.mem_flatMap.mp hw\n      rcases e with ⟨a,t⟩\n      obtain ⟨v,hv,heq⟩ := List.mem_map.mp hw\n      subst w\n      obtain ⟨z,p,k,hsplit,hlen,hweight,hcarry⟩ := ih t v hv\n      obtain ⟨⟨j,hstep⟩,hlow⟩ := edge_weight_and_low s t a he\n      refine ⟨z,a::p,j+k,?_,?_,?_,?_⟩\n      · simpa only [List.cons_append] using congrArg (List.cons a) hsplit\n      · simp only [List.length_cons,hlen]\n      · simp only [List.sum_cons]\n        omega\n      · simpa only [scanCarry,hlow] using hcarry\n\n/-- Residue one from s11 leaves exactly terminal s00 or terminal s11. -/\ntheorem language_residue_one_terminals (m : Nat) (w : List Nat)\n    (hw : w ∈ language m State.s11) (hmod : w.sum % 9 = 1) :\n    ∃ (z : State) (p : List Nat) (k : Nat),\n      w = p ++ suffix z ∧ p.length = m ∧\n      p.sum = statePotential z + 9*k ∧\n      scanCarry w 1 = terminalCarry z ∧\n      (z = State.s00 ∨ z = State.s11) := by\n  obtain ⟨z,p,k,hsplit,hlen,hweight,hcarry⟩ :=\n    language_terminal_certificate m State.s11 w hw\n  have hp : p.sum = statePotential z + 9*k := by\n    simpa only [statePotential,Nat.add_zero] using hweight\n  have hc : scanCarry w 1 = terminalCarry z := by\n    simpa only [low] using hcarry\n  have htotal : w.sum = p.sum + (suffix z).sum := by\n    rw [hsplit,sum_append_nat]\n  have hz : z = State.s00 ∨ z = State.s11 := by\n    cases z with\n    | s00 => exact Or.inl rfl\n    | s01 =>\n        have hp' : p.sum = 4 + 9*k := by simpa only [statePotential] using hp\n        have ht' : w.sum = p.sum + 29 := by simpa [suffix] using htotal\n        omega\n    | s11 => exact Or.inr rfl\n    | s10 =>\n        have hp' : p.sum = 5 + 9*k := by simpa only [statePotential] using hp\n        have ht' : w.sum = p.sum + 9 := by simpa [suffix] using htotal\n        omega\n  exact ⟨z,p,k,hsplit,hlen,hp,hc,hz⟩\n\n/-- The terminal state is correlated with the SAME complete word's low scan. -/\ntheorem language_residue_one_suffixes (m : Nat) (w : List Nat)\n    (hw : w ∈ language m State.s11) (hmod : w.sum % 9 = 1) :\n    ∃ p : List Nat, p.length = m ∧\n      ((w = p ++ [17,2] ∧ scanCarry w 1 = 0) ∨\n       (w = p ++ [7,12] ∧ scanCarry w 1 = 1)) := by\n  obtain ⟨z,p,k,hsplit,hlen,hweight,hcarry,hz⟩ :=\n    language_residue_one_terminals m w hw hmod\n  refine ⟨p,hlen,?_⟩\n  rcases hz with rfl | rfl\n  · apply Or.inr\n    exact ⟨by simpa only [suffix] using hsplit,\n      by simpa only [terminalCarry] using hcarry⟩\n  · apply Or.inl\n    exact ⟨by simpa only [suffix] using hsplit,\n      by simpa only [terminalCarry] using hcarry⟩\n\n#print axioms language_terminal_certificate\n#print axioms language_residue_one_terminals\n#print axioms language_residue_one_suffixes\n\nend P196Research82.BWideCFourGrammarTerminal\n\n"
REPAIR_SOURCE_SHA='2114bd9b646b4571f222fad740c93bac499fc81555a3c4d6a3ff29d89a56cd0d'
REPAIR_SOURCE_BYTES=5431
ORIGINAL_SOURCE_SHA='f60818241551243000dd627ae40451e05c5ccdd29805479daaed59e560770d14'
ORIGINAL_CONTRACT_SHA='af6bbedf1c1e039e896db563132df8762a35fbf4c70e43b8cf22a9f06ff64d52'
REPAIR_CONTRACT_SHA='71f8197c61bca01e64355b755b1d194606fb166f0494d9d4644bfbb82d6ddb3f'
COMPANION_SOURCE_PATH='sources/P196Research82.BWideCFourUniformGrammarResidue.lean.txt'
COMPANION_SOURCE_UTF8="import P196Research82.BWideCFourGrammarTerminal\nimport P196Research82.BWideCFourCorrelatedHistory\nimport P196.Drafts.Agent1CeilhalfVerification.PairWeights\n\n/-!\nSOURCE_ONLY_UNCOMPILED. Uniform necessary suffix refinement on the SAME G1\nactual history. No fourth/fifth or branch-restriction G2 import is used.\nThe actual theorem retains the eight original caller premises and complete\nh/f/g/w packet. No model-only modular premise is added to the actual theorem.\nNo native execution, length census, solver certificate or exclusion is claimed.\n-/\nnamespace P196Research82.BWideCFourUniformGrammarResidue\n\nopen Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection\nopen Direct196Overflow DecimalMass DecimalUnboundedMass\nopen P196Research13.BMiddleActual\nopen P196Research82.BWideCFourGrammarTerminal\n\nset_option autoImplicit false\nset_option Elab.async false\n\nprivate theorem scanCarry_segment (q : Nat → Nat) (start n : Nat) :\n    scanCarry (segment q start n) (carry q start) = carry q (start+n) := by\n  induction n generalizing start with\n  | zero => simp only [segment,scanCarry,Nat.add_zero]\n  | succ n ih =>\n      change scanCarry (segment q (start+1) n) ((q start+carry q start)/10) =\n        carry q (start+(n+1))\n      change scanCarry (segment q (start+1) n) (carry q (start+1)) = _\n      rw [ih (start+1)]\n      congr 1\n      omega\n\nprivate theorem scanCarry_wordPrefix (q : Nat → Nat) (n : Nat) :\n    scanCarry (wordPrefix q n) 0 = carry q n := by\n  simpa only [wordPrefix,carry,Nat.zero_add] using scanCarry_segment q 0 n\n\nprivate theorem sum_append_nat (a b : List Nat) :\n    (a ++ b).sum = a.sum + b.sum := by\n  induction a with\n  | nil => simp\n  | cons x xs ih =>\n      simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]\n\nprivate theorem wordPrefix_sum (q : Nat → Nat) (n : Nat) :\n    (wordPrefix q n).sum = wordSum q n := by\n  rw [wordPrefix_eq_range_map]\n  induction n with\n  | zero => rfl\n  | succ n ih =>\n      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,\n        sum_append_nat,List.sum_cons,List.sum_nil,Nat.add_zero,wordSum,ih]\n\nprivate theorem four_middle_weight_identity (f : Nat → Nat) (r k : Nat)\n    (hmiddle : ∀ i, i < 4 → columnSum f (2*r+4) (r+i) = k) :\n    wordSum f (2*r+4) = wordSum (columnSum f (2*r+4)) r + 2*k := by\n  have hm0 := hmiddle 0 (by decide)\n  have hm1 := hmiddle 1 (by decide)\n  simp only [Nat.add_zero,columnSum,reflected,\n    show 2*r+4-1-r = r+3 by omega,\n    show 2*r+4-1-(r+1) = r+2 by omega] at hm0 hm1\n  have hmid : wordSum (fun i => f (r+i)) 4 = 2*k := by\n    simp only [wordSum,Nat.add_zero]\n    omega\n  have href : wordSum (reflected f (2*r+4)) r =\n      wordSum (fun i => f (r+4+i)) r := by\n    calc\n      wordSum (reflected f (2*r+4)) r =\n          wordSum (reflected (fun i => f (r+4+i)) r) r := by\n        apply wordSum_congr\n        intro i hi\n        simp only [reflected]\n        congr 1\n        omega\n      _ = wordSum (fun i => f (r+4+i)) r :=\n        wordSum_reflected (fun i => f (r+4+i)) r\n  have hpre : wordSum (columnSum f (2*r+4)) r =\n      wordSum f r + wordSum (reflected f (2*r+4)) r :=\n    wordSum_add f (reflected f (2*r+4)) r\n  have hs : wordSum f (2*r+4) =\n      wordSum f r + wordSum (fun i => f (r+i)) 4 +\n        wordSum (fun i => f (r+4+i)) r := by\n    have h1 := wordSum_split f r (4+r)\n    have h2 := wordSum_split (fun i => f (r+i)) 4 r\n    rw [show r+(4+r)=2*r+4 by omega,h2] at h1\n    simpa only [Nat.add_assoc] using h1\n  omega\n\nprivate theorem row_grammar_residue (L m : Nat) (f : Nat → Nat)\n    (w : List Nat) (k : Nat) (hL : L = 2*(m+4)+4)\n    (hp : wordPrefix (columnSum f L) (m+4) = 2 :: 17 :: w)\n    (hmiddle : ∀ i, i < 4 → columnSum f L (m+4+i) = k)\n    (hk : k = 0 ∨ k = 9) (hmod : wordSum f L % 9 = 2) :\n    w.sum % 9 = 1 := by\n  subst L\n  have hs := four_middle_weight_identity f (m+4) k hmiddle\n  have hpSum := congrArg List.sum hp\n  rw [wordPrefix_sum] at hpSum\n  rw [hpSum] at hs\n  have hs' : wordSum f (2*(m+4)+4) = 19+w.sum+2*k := by\n    simp only [List.sum_cons,List.sum_nil] at hs\n    omega\n  rcases hk with hk | hk <;> subst k <;> omega\n\n\n-- Reused verbatim generic private helper from the frozen finite draft.\nprivate theorem prefix_four_constant (q : Nat → Nat) (k : Nat)\n    (hp : wordPrefix q 4 = [k,k,k,k]) :\n    ∀ i, i < 4 → q i = k := by\n  intro i hi\n  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega\n  rcases hi4 with rfl | rfl | rfl | rfl\n  · have he := congrArg (fun xs : List Nat => xs[0]?) hp\n    simpa [wordPrefix_eq_range_map, List.range_succ] using he\n  · have he := congrArg (fun xs : List Nat => xs[1]?) hp\n    simpa [wordPrefix_eq_range_map, List.range_succ] using he\n  · have he := congrArg (fun xs : List Nat => xs[2]?) hp\n    simpa [wordPrefix_eq_range_map, List.range_succ] using he\n  · have he := congrArg (fun xs : List Nat => xs[3]?) hp\n    simpa [wordPrefix_eq_range_map, List.range_succ] using he\n\n/-- The generic row lemma retains its explicit finite-row residue premise. -/\ntheorem uniform_correlated_row_partition (L m : Nat) (f g : Nat → Nat)\n    (w : List Nat) (hL : L = 2*(m+4)+4)\n    (hw : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)\n    (hp : wordPrefix (columnSum f L) (m+4) = 2 :: 17 :: w)\n    (hmod : wordSum f L % 9 = 2)\n    (hcases : (carry (columnSum f L) (m+4) = 0 ∧\n        carry (columnSum f L) (m+4+4) = 0 ∧\n        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧\n        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨\n         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨\n      (carry (columnSum f L) (m+4) = 1 ∧\n        carry (columnSum f L) (m+4+4) = 1 ∧\n        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧\n        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) :\n    ∃ p : List Nat, p.length = m ∧\n      ((w = p ++ [17,2] ∧ carry (columnSum f L) (m+4) = 0 ∧\n        carry (columnSum f L) (m+4+4) = 0 ∧\n        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧\n        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨\n         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨\n       (w = p ++ [7,12] ∧ carry (columnSum f L) (m+4) = 1 ∧\n        carry (columnSum f L) (m+4+4) = 1 ∧\n        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧\n        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) := by\n  have hc : scanCarry w 1 = carry (columnSum f L) (m+4) := by\n    have hfull := scanCarry_wordPrefix (columnSum f L) (m+4)\n    rw [hp] at hfull\n    change scanCarry w 1 = carry (columnSum f L) (m+4) at hfull\n    exact hfull\n  rcases hcases with hz | hn\n  · have hm := prefix_four_constant\n      (fun i => columnSum f L (m+4+i)) 0 hz.2.2.1\n    have hres := row_grammar_residue L m f w 0 hL hp hm (Or.inl rfl) hmod\n    obtain ⟨p,hlen,hpCases⟩ := language_residue_one_suffixes m w hw hres\n    refine ⟨p,hlen,?_⟩\n    rcases hpCases with ⟨hword,hcarry⟩ | ⟨hword,hcarry⟩\n    · exact Or.inl ⟨hword,hz⟩\n    · have hz0 := hz.1\n      omega\n  · have hm := prefix_four_constant\n      (fun i => columnSum f L (m+4+i)) 9 hn.2.2.1\n    have hres := row_grammar_residue L m f w 9 hL hp hm (Or.inr rfl) hmod\n    obtain ⟨p,hlen,hpCases⟩ := language_residue_one_suffixes m w hw hres\n    refine ⟨p,hlen,?_⟩\n    rcases hpCases with ⟨hword,hcarry⟩ | ⟨hword,hcarry⟩\n    · have hn1 := hn.1\n      omega\n    · exact Or.inr ⟨hword,hn⟩\n\nprivate theorem value_mod9_wordSum (f : Nat → Nat) (L : Nat) :\n    value f L % 9 = wordSum f L % 9 := by\n  have hpow (i : Nat) : 10^i % 9 = 1 := by\n    have hrem : i % 1 = 0 := by omega\n    calc\n      10^i % 9 = 10^(i%1) % 9 :=\n        ExactLengthResidues.pow_mod_reduce_period 10 9 1 i (by decide)\n      _ = 10^0 % 9 := congrArg (fun j : Nat => 10^j % 9) hrem\n      _ = 1 := rfl\n  induction L with\n  | zero => rfl\n  | succ L ih =>\n      calc\n        value f (L+1) % 9 =\n            (value f L % 9 + (f L * 10^L) % 9) % 9 :=\n          Nat.add_mod (value f L) (f L * 10^L) 9\n        _ = (wordSum f L % 9 + f L % 9) % 9 := by\n          rw [ih,Nat.mul_mod,hpow L]\n          simp only [Nat.mul_one,Nat.mod_mod]\n        _ = wordSum f (L+1) % 9 :=\n          (Nat.add_mod (wordSum f L) (f L) 9).symm\n\nprivate theorem actual_two_predecessor_residue (t : Nat)\n    (ht : 2 ≤ t) (hres : orbit 196 t % 9 = 8) :\n    orbit 196 (t-2) % 9 = 2 := by\n  have h1 := Lychrel196.step_mod9 (orbit 196 (t-2))\n  change orbit 196 (t-2+1) % 9 = (2*orbit 196 (t-2)) % 9 at h1\n  rw [show t-2+1=t-1 by omega] at h1\n  have h2 := Lychrel196.step_mod9 (orbit 196 (t-1))\n  change orbit 196 (t-1+1) % 9 = (2*orbit 196 (t-1)) % 9 at h2\n  rw [show t-1+1=t by omega] at h2\n  rw [Nat.mul_mod] at h1 h2\n  simp only [show (2 : Nat) % 9 = 2 by decide] at h1 h2\n  have hb0 := Nat.mod_lt (orbit 196 (t-2)) (by decide : 0 < 9)\n  have hb1 := Nat.mod_lt (orbit 196 (t-1)) (by decide : 0 < 9)\n  omega\n\n/- Original8-premise G1 declaration retained as an exact type prefix. -/\ntheorem actual_cfour_grammar_terminal_refinement\n    (t L m : Nat) (d : Nat → Nat)\n    (ht : 110 ≤ t) (hm : 4 ≤ m)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hgrowth : carry (columnSum d L) L = 1)\n    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))\n    (hpal : Palindrome (orbit 196 (t+1)))\n    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)\n    (hL : L = 2*(m+4)+4) :\n    ∃ h : MiddleHistory t m 4 d,\n      wordPrefix (fun i => columnSum h.source L (m+4+i)) 4 = [0,0,0,0] ∧\n      (∀ i, i < 4 → h.source (m+4+i) = 0) ∧\n      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t ∧\n      ∃ (f g : Nat → Nat) (w : List Nat),\n        Canonical (orbit 196 (t-2)) f L ∧\n        Canonical (orbit 196 (t-3)) g L ∧\n        carry (columnSum f L) L = 0 ∧ carry (columnSum g L) L = 0 ∧\n        w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11 ∧\n        wordPrefix (columnSum f L) (m+4) = 2 :: 17 :: w ∧\n        wordPrefix (columnSum f L) 3 = [2,17,14] ∧\n        wordPrefix (columnSum g L) 3 = [1,8,17] ∧\n        (∀ i, i < L → output (columnSum f L) i = h.source i) ∧\n        (∀ i, i < L → output (columnSum g L) i = f i) ∧\n        (∀ i, i < L → nextColumns (columnSum f L) L i = columnSum h.source L i) ∧\n        (∀ i, i < L → nextColumns (columnSum g L) L i = columnSum f L i) ∧\n        ((carry (columnSum f L) (m+4) = 0 ∧\n          carry (columnSum f L) (m+4+4) = 0 ∧\n          wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧\n          (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨\n           wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨\n         (carry (columnSum f L) (m+4) = 1 ∧\n          carry (columnSum f L) (m+4+4) = 1 ∧\n          wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧\n          (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) ∧\n        ∃ p : List Nat, p.length = m ∧\n      ((w = p ++ [17,2] ∧ carry (columnSum f L) (m+4) = 0 ∧\n        carry (columnSum f L) (m+4+4) = 0 ∧\n        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧\n        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨\n         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨\n       (w = p ++ [7,12] ∧ carry (columnSum f L) (m+4) = 1 ∧\n        carry (columnSum f L) (m+4+4) = 1 ∧\n        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧\n        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) := by\n  obtain ⟨h,hzero,hzeroDigits,hresidue,hphase,hfrontier,f,g,w,\n      hf,hg,hcf,hcg,hw,hpf,hheadf,hheadg,\n      hdigitsfe,hdigitsgf,hcolsfe,hcolsgf,hcases⟩ :=\n    P196Research82.BWideCFourCorrelatedHistory.actual_cfour_complete_second_third_history\n      t L m d ht hm hcan hgrowth hfirst hpal hp hL\n  have hprevious := actual_two_predecessor_residue t (by omega) hresidue\n  have hfmod : wordSum f L % 9 = 2 := by\n    calc\n      wordSum f L % 9 = value f L % 9 := (value_mod9_wordSum f L).symm\n      _ = orbit 196 (t-2) % 9 := congrArg (fun n : Nat => n % 9) hf.2.2.2\n      _ = 2 := hprevious\n  have hterminal := uniform_correlated_row_partition L m f g w hL hw hpf hfmod hcases\n  exact ⟨h,hzero,hzeroDigits,hresidue,hphase,hfrontier,f,g,w,\n    hf,hg,hcf,hcg,hw,hpf,hheadf,hheadg,\n    hdigitsfe,hdigitsgf,hcolsfe,hcolsgf,hcases,hterminal⟩\n\n#print axioms uniform_correlated_row_partition\n#print axioms actual_cfour_grammar_terminal_refinement\n\ntheorem actual_two_predecessor_wordSum_mod9\n    (t L : Nat) (f : Nat → Nat)\n    (ht : 2 ≤ t)\n    (hf : Canonical (orbit 196 (t-2)) f L)\n    (hres : orbit 196 t % 9 = 8) :\n    wordSum f L % 9 = 2 := by\n  calc\n    wordSum f L % 9 = value f L % 9 := (value_mod9_wordSum f L).symm\n    _ = orbit 196 (t-2) % 9 :=\n      congrArg (fun n : Nat => n % 9) hf.2.2.2\n    _ = 2 := actual_two_predecessor_residue t ht hres\n\n#print axioms actual_two_predecessor_wordSum_mod9\n\nend P196Research82.BWideCFourUniformGrammarResidue\n"
COMPANION_SOURCE_SHA='4ea7eff25ac01cd6645546dfbcf4698e542316419a74734ce0a14273ecc7754b'
COMPANION_SOURCE_BYTES=13014
ORIGINAL_COMPANION_SOURCE_SHA='521e82e829c9025a6987d58511938ab2d17919db6729bdd33684dd41035e6398'
TASK='p196-c4-uniform-v2-native-2-6-r85'
def event(value):
    if 'structuredContent' in value:value=value['structuredContent']
    if 'event' in value:value=value['event']
    return value
def claim(value):
    if 'structuredContent' in value:value=value['structuredContent']
    return value['task']
def record(c,path,raw):
    return {'path':path,'bytes':len(raw),'sha256':c.digest(raw)}
def apply_overlay(c,original,destination,assembly_raw,allocation_raw,allocation_pin,
                  authority,successor_gate,successor_authority,historical_allocation,receipt_path):
    original,destination,receipt_path=map(Path,(original,destination,receipt_path))
    c.need(original.is_absolute() and original.resolve()==original and original.is_dir()
           and destination.is_absolute() and destination.resolve()==destination
           and not destination.exists() and not destination.is_symlink()
           and original not in destination.parents and destination not in original.parents
           and receipt_path.is_absolute() and receipt_path.resolve()==receipt_path
           and not receipt_path.exists() and not receipt_path.is_symlink()
           and destination not in receipt_path.parents and original not in receipt_path.parents,
           'Fresh isolated successor packet and separate receipt required')
    before_raw=c.read_file(original/'input-manifest.json',BASE97_SHA)
    before=c.decode_json(before_raw);assembly=c.decode_json(assembly_raw)
    c.need(assembly['schema']=='manager85-new-uniform-inactive-assembly-result-v1'
           and assembly['status']=='INACTIVE_COMPLETE_CONTROL_PACKET_G1_ACCEPTANCE97_BOUND'
           and assembly['controller_sha256']==LEGACY_GATE_SHA
           and assembly['manifest_sha256']==BASE97_SHA and assembly['file_count']==184
           and assembly['native_invocations']==0 and assembly['activation_enabled'] is False,
           'Original completed184-member assembly must remain genuine')
    c.need(before['activation_enabled'] is False and before['accepted_input_count']==97
           and before['native_scope_sha256']==ORIGINAL_SCOPE_SHA and before['native_allocation_receipt'] is None
           and all(v is None for v in before['execution_authority'].values())
           and before['native_claim'] is None and before['final_grant'] is None,
           'Only the exact unallocated genuine97 preimage may be overlaid')
    rows={r['path']:r for r in before['files']}
    names=set()
    for p in original.rglob('*'):
        c.need(not p.is_symlink(),'No original packet links permitted')
        if p.is_file():names.add(p.relative_to(original).as_posix())
        else:c.need(p.is_dir(),'No special original packet member permitted')
    c.need(len(rows)==len(before['files'])==183
           and names==set(rows)|{'input-manifest.json'},'Original184 closed inventory mismatch')
    original_source=c.read_file(original/REPAIR_SOURCE_PATH,ORIGINAL_SOURCE_SHA)
    original_contract_raw=c.read_file(original/'evidence/input-contract.json',ORIGINAL_CONTRACT_SHA)
    repaired_source=REPAIR_SOURCE_UTF8.encode('utf-8')
    c.need(len(original_source)==5221 and len(original_contract_raw)==255129
           and len(repaired_source)==REPAIR_SOURCE_BYTES and c.digest(repaired_source)==REPAIR_SOURCE_SHA,
           'Exact original and repaired proof-only source identities required')
    repaired_targets=copy.deepcopy(before['targets'])
    c.need(len(repaired_targets)==2 and repaired_targets[0]['packet_source_path']==REPAIR_SOURCE_PATH
           and repaired_targets[0]['source_bytes']==5221
           and repaired_targets[0]['source_sha256']==ORIGINAL_SOURCE_SHA,
           'Only original GrammarTerminal source may be replaced')
    source_text=repaired_source.decode('utf-8')
    c.need([x[len('import '):] for x in source_text.splitlines() if x.startswith('import ')]
           ==repaired_targets[0]['imports'],'Proof repair imports changed')
    for endpoint,declaration in repaired_targets[0]['expected_public_declarations'].items():
        token='theorem '+endpoint.rsplit('.',1)[-1]
        c.need(source_text.count(token)==1,'Unique public proof-repair declaration required')
        start=source_text.index(token);stop=source_text.index(':=',start)
        c.need(source_text[start:stop].rstrip()==declaration,'Complete public proof-repair type changed')
    repaired_targets[0]['source_bytes']=REPAIR_SOURCE_BYTES
    repaired_targets[0]['source_sha256']=REPAIR_SOURCE_SHA
    original_companion=c.read_file(original/COMPANION_SOURCE_PATH,ORIGINAL_COMPANION_SOURCE_SHA)
    repaired_companion=COMPANION_SOURCE_UTF8.encode('utf-8')
    c.need(len(original_companion)==12685
           and len(repaired_companion)==COMPANION_SOURCE_BYTES
           and c.digest(repaired_companion)==COMPANION_SOURCE_SHA
           and repaired_targets[1]['packet_source_path']==COMPANION_SOURCE_PATH
           and repaired_targets[1]['source_bytes']==12685
           and repaired_targets[1]['source_sha256']==ORIGINAL_COMPANION_SOURCE_SHA,
           'Exact original and corrected companion source required')
    companion_text=repaired_companion.decode('utf-8')
    c.need([x[len('import '):] for x in companion_text.splitlines() if x.startswith('import ')]
           ==repaired_targets[1]['imports'],'Companion proof repair imports changed')
    for endpoint,declaration in repaired_targets[1]['expected_public_declarations'].items():
        token='theorem '+endpoint.rsplit('.',1)[-1]
        c.need(companion_text.count(token)==1,'Unique companion public declaration required')
        start=companion_text.index(token);stop=companion_text.index(':=',start)
        c.need(companion_text[start:stop].rstrip()==declaration,'Complete companion public type changed')
    repaired_targets[1]['source_bytes']=COMPANION_SOURCE_BYTES
    repaired_targets[1]['source_sha256']=COMPANION_SOURCE_SHA
    repaired_contract=c.decode_json(original_contract_raw)
    c.need(repaired_contract['targets']==before['targets'],'Original target contract mismatch')
    repaired_contract['targets']=copy.deepcopy(repaired_targets)
    repaired_contract_raw=c.canonical(repaired_contract)
    c.need(c.digest(repaired_contract_raw)==REPAIR_CONTRACT_SHA,'Repaired contract identity')
    scope_input={k:copy.deepcopy(before[k]) for k in
                 ('targets','accepted_imports','future_G1_inputs','same_witness_contract')}
    scope_input['targets']=copy.deepcopy(repaired_targets)
    c.need(c.digest(c.canonical(scope_input))==SCOPE_SHA,'Exact corrected-source scope digest')
    old_gate=c.read_file(original/'gate.py',LEGACY_GATE_SHA)
    old_authority=c.read_file(original/'native_authority_adapter.py',LEGACY_AUTHORITY_SHA)
    c.need(c.digest(successor_gate)==SUCCESSOR_GATE_SHA and len(successor_gate)==30691
           and c.digest(successor_authority)==SUCCESSOR_AUTHORITY_SHA and len(successor_authority)==10992
           and c.digest(historical_allocation)==HISTORICAL_ALLOCATION_SHA and len(historical_allocation)==6402,
           'Only exact current controls and historical7239 may be used')
    c.need(len(allocation_raw)==allocation_pin['bytes']
           and c.digest(allocation_raw)==allocation_pin['sha256'],
           'Genuine successor allocation bytes differ from explicit pin')
    allocation=c.decode_json(allocation_raw);task=claim(allocation['native_claim'])
    ev=event(allocation['allocation_event'])
    c.need(set(authority)==set(c.IDENTITY_FIELDS)
           and authority['native_task_id']==TASK and authority['native_fence']==3
           and authority['native_owner_agent_number']==authority['executor_agent_number']==181
           and task['taskId']==TASK and task['fence']==3 and task['agentNumber']==181
           and task['status']=='active'
           and ev['actor']=='agent:181' and ev['sender']['kind']=='agent'
           and ev['sender']['number']==181 and ev['kind']=='message'
           and type(ev['seq']) is int and ev['seq']>7547
           and authority['native_allocation_event']==ev['seq'],
           'Actual successor181/fence3 allocation required; historical85 is not current')
    c.need(allocation['schema']=='manager85-uniform-v2-actual-allocation-v1'
           and allocation['current_scope_event']==authority['current_scope_event']
           and allocation['priority_order_event']==authority['priority_order_event']
           and allocation['native_scope_sha256']==SCOPE_SHA
           and allocation['modules']==[t['module'] for t in before['targets']]
           and allocation['endpoint_count']==6 and allocation['expected_accepted_input_count']==97,
           'Successor allocation must bind unchanged two/six/97 mathematical scope')
    replacements={'gate.py':successor_gate,'native_authority_adapter.py':successor_authority,
                  REPAIR_SOURCE_PATH:repaired_source,COMPANION_SOURCE_PATH:repaired_companion,
                  'evidence/input-contract.json':repaired_contract_raw}
    additions={'history/successor181/gate85.py':old_gate,
               'history/successor181/native_authority_adapter85.py':old_authority,
               'history/successor181/allocation7239.json':historical_allocation,
               'evidence/actual_uniform_allocation.json':allocation_raw}
    c.need(set(additions).isdisjoint(rows),'Successor historical/current additions overlap')
    post=copy.deepcopy(before);postrows={r['path']:r for r in post['files']}
    post['targets']=copy.deepcopy(repaired_targets);post['native_scope_sha256']=SCOPE_SHA
    destination.parent.mkdir(parents=True,exist_ok=True)
    destination.mkdir(mode=0o700)
    for name,row in sorted(rows.items()):
        c.need(name and not name.startswith('/') and '\\' not in name
               and all(p not in ('','.','..') for p in name.split('/')),'Unsafe original member')
        raw=c.read_file(original/name,row['sha256'])
        c.need(len(raw)==row['bytes'],'Original member size changed')
        selected=replacements.get(name,raw)
        path=destination/name;path.parent.mkdir(parents=True,exist_ok=True)
        c.write_new(path.parent,path.name,selected)
        if name in replacements:postrows[name]=record(c,name,selected)
    for name,raw in sorted(additions.items()):
        path=destination/name;path.parent.mkdir(parents=True,exist_ok=True)
        c.write_new(path.parent,path.name,raw);postrows[name]=record(c,name,raw)
    post['files']=[postrows[n] for n in sorted(postrows)]
    for key in c.IDENTITY_FIELDS:post['execution_authority'][key]=authority[key]
    post['native_allocation_receipt']=postrows['evidence/actual_uniform_allocation.json']
    post['status']='INACTIVE_NEW_ASSEMBLY_G1_INPUT97_AND_SUCCESSOR181_ALLOCATION_BOUND'
    c.need(len(postrows)==187 and post['activation_enabled'] is False
           and post['native_claim'] is None and post['final_grant'] is None and post['actual_run'] is None,
           'Overlay may prepare only an inactive188-member packet')
    inverse=copy.deepcopy(post)
    inverse_rows={r['path']:r for r in inverse['files']}
    for name in additions:del inverse_rows[name]
    for name in replacements:inverse_rows[name]=copy.deepcopy(rows[name])
    inverse['files']=[inverse_rows[n] for n in sorted(inverse_rows)]
    inverse['targets']=copy.deepcopy(before['targets'])
    inverse['native_scope_sha256']=before['native_scope_sha256']
    inverse['execution_authority']=copy.deepcopy(before['execution_authority'])
    inverse['native_allocation_receipt']=None;inverse['status']=before['status']
    c.need(c.canonical(inverse)==before_raw,'Full successor manifest inverse differs')
    after_raw=c.canonical(post)
    c.write_new(destination,'input-manifest.json',after_raw)
    c.need(c.read_file(destination/'input-manifest.json',c.digest(after_raw))==after_raw,
           'Full successor manifest readback mismatch')
    output_names=set()
    for p in destination.rglob('*'):
        c.need(not p.is_symlink(),'Successor packet link forbidden')
        if p.is_file():output_names.add(p.relative_to(destination).as_posix())
        else:c.need(p.is_dir(),'Successor special member forbidden')
    c.need(output_names==set(postrows)|{'input-manifest.json'},'New188 closed inventory mismatch')
    for name in set(replacements)|set(additions):
        c.need(c.read_file(destination/name,postrows[name]['sha256'])==
               (replacements[name] if name in replacements else additions[name]),
               'Changed successor member full readback mismatch')
    receipt={
        'schema':'manager85-uniform-successor-authority-overlay-v1',
        'status':'EXACT_INACTIVE_SUCCESSOR181_AUTHORITY_BOUND_NO_NATIVE',
        'native_calls':0,'activation_enabled':False,'original_assembly_relabelled':False,
        'original_assembly_receipt':{'bytes':len(assembly_raw),'sha256':c.digest(assembly_raw)},
        'original_preallocation_manifest':{'body':before_raw.decode('utf-8'),
            'bytes':len(before_raw),'sha256':BASE97_SHA},
        'original_controller_sha256':LEGACY_GATE_SHA,
        'original_authority_sha256':LEGACY_AUTHORITY_SHA,
        'controller_sha256':SUCCESSOR_GATE_SHA,'authority_sha256':SUCCESSOR_AUTHORITY_SHA,
        'original_closed_member_count':184,'new_closed_member_count':188,
        'post_manifest':{'bytes':len(after_raw),'sha256':c.digest(after_raw)},
        'native_scope_sha256':SCOPE_SHA,
        'proof_only_source_repair':{
            'source_path':REPAIR_SOURCE_PATH,
            'original_source':record(c,str(original/REPAIR_SOURCE_PATH),original_source),
            'corrected_source':record(c,REPAIR_SOURCE_PATH,repaired_source),
            'original_contract':record(c,str(original/'evidence/input-contract.json'),original_contract_raw),
            'corrected_contract':record(c,'evidence/input-contract.json',repaired_contract_raw),
            'original_scope_sha256':ORIGINAL_SCOPE_SHA,'corrected_scope_sha256':SCOPE_SHA,
            'owner_source_git_blob':'eb26d23138f725e9868e2032983f03284762b882',
            'source_review_sha256':'8813ff0cdf5c7203775ebbc030ec108759155d5192fe1979533560db84282ce9',
            'prior_source_review_sha256':'753a74614afca358f5d133412098fe1d954f15428a4c5832783a520389c5b631',
            'original_assembly_directory':str(original),'original_assembly_modified':False,
            'public_types_and_audits_unchanged':True,'accepted97_unchanged':True,
            'source_owner':82,'new_source_compiled':False,'new_proof_acceptance':False},
        'companion_source_repair':{
            'source_path':COMPANION_SOURCE_PATH,
            'original_source':record(c,str(original/COMPANION_SOURCE_PATH),original_companion),
            'corrected_source':record(c,COMPANION_SOURCE_PATH,repaired_companion),
            'owner_source_git_blob':'43c835e3970cf099b1931b27d95d4b00ee33c2c9',
            'source_review_sha256':'98c38e6f0c52c5aac402a72a31d35cf517cf7549fc55d47e21c68bef0cabb3c6',
            'source_review_record_sha256':'dffbc10bf96f26a1802876867ea030f179a6bd1416d2435fe678288d42333b2b',
            'source_owner':82,'new_source_compiled':False,'new_proof_acceptance':False},
        'exact_replacements':[{'path':name,'before':rows[name],'after':postrows[name],
            'preimage_path':('history/successor181/'+
            ('gate85.py' if name=='gate.py' else 'native_authority_adapter85.py'))
            if name in ('gate.py','native_authority_adapter.py') else str(original/name)}
            for name in sorted(replacements)],
        'exact_additions':[postrows[name] for name in sorted(additions)],
        'allocation_record':post['native_allocation_receipt'],
        'actual_execution_authority':copy.deepcopy(authority),
        'historical_allocation_sha256':HISTORICAL_ALLOCATION_SHA,
        'full_manifest_inverse_passed':True,'changed_member_readbacks_passed':True,
        'unchanged_member_records_preserved':True,'all_copy_writes_completed':True,
        'subsequent_current_packet_reader_completed':False,
        'accepted_input_count':97,'new_module_count':2,'endpoint_count':6,
        'accepted_dependencies_rebuilt_or_replayed':False,
        'new_canonical_keys':0,'new_proof_acceptance':False,'actual_root_grant':None}
    receipt_raw=c.canonical(receipt)
    receipt_path.parent.mkdir(parents=True,exist_ok=True)
    c.write_new(receipt_path.parent,receipt_path.name,receipt_raw)
    return post,after_raw,receipt_raw
