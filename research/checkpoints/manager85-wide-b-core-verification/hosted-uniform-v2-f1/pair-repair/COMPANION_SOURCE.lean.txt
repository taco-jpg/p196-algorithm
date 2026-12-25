import P196Research82.BWideCFourGrammarTerminal
import P196Research82.BWideCFourCorrelatedHistory
import P196.Drafts.Agent1CeilhalfVerification.PairWeights

/-!
SOURCE_ONLY_UNCOMPILED. Uniform necessary suffix refinement on the SAME G1
actual history. No fourth/fifth or branch-restriction G2 import is used.
The actual theorem retains the eight original caller premises and complete
h/f/g/w packet. No model-only modular premise is added to the actual theorem.
No native execution, length census, solver certificate or exclusion is claimed.
-/
namespace P196Research82.BWideCFourUniformGrammarResidue

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow DecimalMass DecimalUnboundedMass
open P196Research13.BMiddleActual
open P196Research82.BWideCFourGrammarTerminal

set_option autoImplicit false
set_option Elab.async false

private theorem scanCarry_segment (q : Nat → Nat) (start n : Nat) :
    scanCarry (segment q start n) (carry q start) = carry q (start+n) := by
  induction n generalizing start with
  | zero => simp only [segment,scanCarry,Nat.add_zero]
  | succ n ih =>
      change scanCarry (segment q (start+1) n) ((q start+carry q start)/10) =
        carry q (start+(n+1))
      change scanCarry (segment q (start+1) n) (carry q (start+1)) = _
      rw [ih (start+1)]
      congr 1
      omega

private theorem scanCarry_wordPrefix (q : Nat → Nat) (n : Nat) :
    scanCarry (wordPrefix q n) 0 = carry q n := by
  simpa only [wordPrefix,carry,Nat.zero_add] using scanCarry_segment q 0 n

private theorem sum_append_nat (a b : List Nat) :
    (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.cons_append,List.sum_cons,ih,Nat.add_assoc]

private theorem wordPrefix_sum (q : Nat → Nat) (n : Nat) :
    (wordPrefix q n).sum = wordSum q n := by
  rw [wordPrefix_eq_range_map]
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil,
        sum_append_nat,List.sum_cons,List.sum_nil,Nat.add_zero,wordSum,ih]

private theorem four_middle_weight_identity (f : Nat → Nat) (r k : Nat)
    (hmiddle : ∀ i, i < 4 → columnSum f (2*r+4) (r+i) = k) :
    wordSum f (2*r+4) = wordSum (columnSum f (2*r+4)) r + 2*k := by
  have hm0 := hmiddle 0 (by decide)
  have hm1 := hmiddle 1 (by decide)
  simp only [Nat.add_zero,columnSum,reflected,
    show 2*r+4-1-r = r+3 by omega,
    show 2*r+4-1-(r+1) = r+2 by omega] at hm0 hm1
  have hmid : wordSum (fun i => f (r+i)) 4 = 2*k := by
    simp only [wordSum,Nat.add_zero]
    omega
  have href : wordSum (reflected f (2*r+4)) r =
      wordSum (fun i => f (r+4+i)) r := by
    calc
      wordSum (reflected f (2*r+4)) r =
          wordSum (reflected (fun i => f (r+4+i)) r) r := by
        apply wordSum_congr
        intro i hi
        simp only [reflected]
        congr 1
        omega
      _ = wordSum (fun i => f (r+4+i)) r :=
        wordSum_reflected (fun i => f (r+4+i)) r
  have hpre : wordSum (columnSum f (2*r+4)) r =
      wordSum f r + wordSum (reflected f (2*r+4)) r :=
    wordSum_add f (reflected f (2*r+4)) r
  have hs : wordSum f (2*r+4) =
      wordSum f r + wordSum (fun i => f (r+i)) 4 +
        wordSum (fun i => f (r+4+i)) r := by
    have h1 := wordSum_split f r (4+r)
    have h2 := wordSum_split (fun i => f (r+i)) 4 r
    rw [show r+(4+r)=2*r+4 by omega,h2] at h1
    simpa only [Nat.add_assoc] using h1
  omega

private theorem row_grammar_residue (L m : Nat) (f : Nat → Nat)
    (w : List Nat) (k : Nat) (hL : L = 2*(m+4)+4)
    (hp : wordPrefix (columnSum f L) (m+4) = 2 :: 17 :: w)
    (hmiddle : ∀ i, i < 4 → columnSum f L (m+4+i) = k)
    (hk : k = 0 ∨ k = 9) (hmod : wordSum f L % 9 = 2) :
    w.sum % 9 = 1 := by
  subst L
  have hs := four_middle_weight_identity f (m+4) k hmiddle
  have hpSum := congrArg List.sum hp
  rw [wordPrefix_sum] at hpSum
  rw [hpSum] at hs
  have hs' : wordSum f (2*(m+4)+4) = 19+w.sum+2*k := by
    simp only [List.sum_cons,List.sum_nil] at hs
    omega
  rcases hk with hk | hk <;> subst k <;> omega


-- Reused verbatim generic private helper from the frozen finite draft.
private theorem prefix_four_constant (q : Nat → Nat) (k : Nat)
    (hp : wordPrefix q 4 = [k,k,k,k]) :
    ∀ i, i < 4 → q i = k := by
  intro i hi
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · have he := congrArg (fun xs : List Nat => xs[0]?) hp
    simpa [wordPrefix_eq_range_map, List.range_succ] using he
  · have he := congrArg (fun xs : List Nat => xs[1]?) hp
    simpa [wordPrefix_eq_range_map, List.range_succ] using he
  · have he := congrArg (fun xs : List Nat => xs[2]?) hp
    simpa [wordPrefix_eq_range_map, List.range_succ] using he
  · have he := congrArg (fun xs : List Nat => xs[3]?) hp
    simpa [wordPrefix_eq_range_map, List.range_succ] using he

/-- The generic row lemma retains its explicit finite-row residue premise. -/
theorem uniform_correlated_row_partition (L m : Nat) (f g : Nat → Nat)
    (w : List Nat) (hL : L = 2*(m+4)+4)
    (hw : w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11)
    (hp : wordPrefix (columnSum f L) (m+4) = 2 :: 17 :: w)
    (hmod : wordSum f L % 9 = 2)
    (hcases : (carry (columnSum f L) (m+4) = 0 ∧
        carry (columnSum f L) (m+4+4) = 0 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧
        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨
         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨
      (carry (columnSum f L) (m+4) = 1 ∧
        carry (columnSum f L) (m+4+4) = 1 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧
        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) :
    ∃ p : List Nat, p.length = m ∧
      ((w = p ++ [17,2] ∧ carry (columnSum f L) (m+4) = 0 ∧
        carry (columnSum f L) (m+4+4) = 0 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧
        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨
         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨
       (w = p ++ [7,12] ∧ carry (columnSum f L) (m+4) = 1 ∧
        carry (columnSum f L) (m+4+4) = 1 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧
        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) := by
  have hc : scanCarry w 1 = carry (columnSum f L) (m+4) := by
    have hfull := scanCarry_wordPrefix (columnSum f L) (m+4)
    rw [hp] at hfull
    change scanCarry w 1 = carry (columnSum f L) (m+4) at hfull
    exact hfull
  rcases hcases with hz | hn
  · have hm := prefix_four_constant
      (fun i => columnSum f L (m+4+i)) 0 hz.2.2.1
    have hres := row_grammar_residue L m f w 0 hL hp hm (Or.inl rfl) hmod
    obtain ⟨p,hlen,hpCases⟩ := language_residue_one_suffixes m w hw hres
    refine ⟨p,hlen,?_⟩
    rcases hpCases with ⟨hword,hcarry⟩ | ⟨hword,hcarry⟩
    · exact Or.inl ⟨hword,hz⟩
    · have hz0 := hz.1
      omega
  · have hm := prefix_four_constant
      (fun i => columnSum f L (m+4+i)) 9 hn.2.2.1
    have hres := row_grammar_residue L m f w 9 hL hp hm (Or.inr rfl) hmod
    obtain ⟨p,hlen,hpCases⟩ := language_residue_one_suffixes m w hw hres
    refine ⟨p,hlen,?_⟩
    rcases hpCases with ⟨hword,hcarry⟩ | ⟨hword,hcarry⟩
    · have hn1 := hn.1
      omega
    · exact Or.inr ⟨hword,hn⟩

private theorem value_mod9_wordSum (f : Nat → Nat) (L : Nat) :
    value f L % 9 = wordSum f L % 9 := by
  have hpow (i : Nat) : 10^i % 9 = 1 := by
    have hrem : i % 1 = 0 := by omega
    calc
      10^i % 9 = 10^(i%1) % 9 :=
        ExactLengthResidues.pow_mod_reduce_period 10 9 1 i (by decide)
      _ = 10^0 % 9 := congrArg (fun j : Nat => 10^j % 9) hrem
      _ = 1 := rfl
  induction L with
  | zero => rfl
  | succ L ih =>
      calc
        value f (L+1) % 9 =
            (value f L % 9 + (f L * 10^L) % 9) % 9 :=
          Nat.add_mod (value f L) (f L * 10^L) 9
        _ = (wordSum f L % 9 + f L % 9) % 9 := by
          rw [ih,Nat.mul_mod,hpow L]
          simp only [Nat.mul_one,Nat.mod_mod]
        _ = wordSum f (L+1) % 9 :=
          (Nat.add_mod (wordSum f L) (f L) 9).symm

private theorem actual_two_predecessor_residue (t : Nat)
    (ht : 2 ≤ t) (hres : orbit 196 t % 9 = 8) :
    orbit 196 (t-2) % 9 = 2 := by
  have h1 := Lychrel196.step_mod9 (orbit 196 (t-2))
  change orbit 196 (t-2+1) % 9 = (2*orbit 196 (t-2)) % 9 at h1
  rw [show t-2+1=t-1 by omega] at h1
  have h2 := Lychrel196.step_mod9 (orbit 196 (t-1))
  change orbit 196 (t-1+1) % 9 = (2*orbit 196 (t-1)) % 9 at h2
  rw [show t-1+1=t by omega] at h2
  rw [Nat.mul_mod] at h1 h2
  simp only [show (2 : Nat) % 9 = 2 by decide] at h1 h2
  have hb0 := Nat.mod_lt (orbit 196 (t-2)) (by decide : 0 < 9)
  have hb1 := Nat.mod_lt (orbit 196 (t-1)) (by decide : 0 < 9)
  omega

/- Original8-premise G1 declaration retained as an exact type prefix. -/
theorem actual_cfour_grammar_terminal_refinement
    (t L m : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d L)
    (hgrowth : carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t+1)))
    (hp : wordPrefix (columnSum d L) (m+4) = ZeroGapB.target m 11)
    (hL : L = 2*(m+4)+4) :
    ∃ h : MiddleHistory t m 4 d,
      wordPrefix (fun i => columnSum h.source L (m+4+i)) 4 = [0,0,0,0] ∧
      (∀ i, i < 4 → h.source (m+4+i) = 0) ∧
      orbit 196 t % 9 = 8 ∧ t % 6 = 5 ∧ 113 ≤ t ∧
      ∃ (f g : Nat → Nat) (w : List Nat),
        Canonical (orbit 196 (t-2)) f L ∧
        Canonical (orbit 196 (t-3)) g L ∧
        carry (columnSum f L) L = 0 ∧ carry (columnSum g L) L = 0 ∧
        w ∈ ZeroGapBSecond.language m ZeroGapBSecond.State.s11 ∧
        wordPrefix (columnSum f L) (m+4) = 2 :: 17 :: w ∧
        wordPrefix (columnSum f L) 3 = [2,17,14] ∧
        wordPrefix (columnSum g L) 3 = [1,8,17] ∧
        (∀ i, i < L → output (columnSum f L) i = h.source i) ∧
        (∀ i, i < L → output (columnSum g L) i = f i) ∧
        (∀ i, i < L → nextColumns (columnSum f L) L i = columnSum h.source L i) ∧
        (∀ i, i < L → nextColumns (columnSum g L) L i = columnSum f L i) ∧
        ((carry (columnSum f L) (m+4) = 0 ∧
          carry (columnSum f L) (m+4+4) = 0 ∧
          wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧
          (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨
           wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨
         (carry (columnSum f L) (m+4) = 1 ∧
          carry (columnSum f L) (m+4+4) = 1 ∧
          wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧
          (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) ∧
        ∃ p : List Nat, p.length = m ∧
      ((w = p ++ [17,2] ∧ carry (columnSum f L) (m+4) = 0 ∧
        carry (columnSum f L) (m+4+4) = 0 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [0,0,0,0] ∧
        (wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [0,0,0,0] ∨
         wordPrefix (fun i => columnSum g L (m+4+i)) 4 = [9,9,9,9])) ∨
       (w = p ++ [7,12] ∧ carry (columnSum f L) (m+4) = 1 ∧
        carry (columnSum f L) (m+4+4) = 1 ∧
        wordPrefix (fun i => columnSum f L (m+4+i)) 4 = [9,9,9,9] ∧
        (columnSum g L (m+4+1) = 4 ∨ columnSum g L (m+4+1) = 14))) := by
  obtain ⟨h,hzero,hzeroDigits,hresidue,hphase,hfrontier,f,g,w,
      hf,hg,hcf,hcg,hw,hpf,hheadf,hheadg,
      hdigitsfe,hdigitsgf,hcolsfe,hcolsgf,hcases⟩ :=
    P196Research82.BWideCFourCorrelatedHistory.actual_cfour_complete_second_third_history
      t L m d ht hm hcan hgrowth hfirst hpal hp hL
  have hprevious := actual_two_predecessor_residue t (by omega) hresidue
  have hfmod : wordSum f L % 9 = 2 := by
    calc
      wordSum f L % 9 = value f L % 9 := (value_mod9_wordSum f L).symm
      _ = orbit 196 (t-2) % 9 := congrArg (fun n : Nat => n % 9) hf.2.2.2
      _ = 2 := hprevious
  have hterminal := uniform_correlated_row_partition L m f g w hL hw hpf hfmod hcases
  exact ⟨h,hzero,hzeroDigits,hresidue,hphase,hfrontier,f,g,w,
    hf,hg,hcf,hcg,hw,hpf,hheadf,hheadg,
    hdigitsfe,hdigitsgf,hcolsfe,hcolsgf,hcases,hterminal⟩

#print axioms uniform_correlated_row_partition
#print axioms actual_cfour_grammar_terminal_refinement

theorem actual_two_predecessor_wordSum_mod9
    (t L : Nat) (f : Nat → Nat)
    (ht : 2 ≤ t)
    (hf : Canonical (orbit 196 (t-2)) f L)
    (hres : orbit 196 t % 9 = 8) :
    wordSum f L % 9 = 2 := by
  calc
    wordSum f L % 9 = value f L % 9 := (value_mod9_wordSum f L).symm
    _ = orbit 196 (t-2) % 9 :=
      congrArg (fun n : Nat => n % 9) hf.2.2.2
    _ = 2 := actual_two_predecessor_residue t ht hres

#print axioms actual_two_predecessor_wordSum_mod9

end P196Research82.BWideCFourUniformGrammarResidue
