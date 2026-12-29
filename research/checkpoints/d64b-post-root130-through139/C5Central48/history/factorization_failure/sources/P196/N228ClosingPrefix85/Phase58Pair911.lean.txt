import P196.N228ClosingPrefix85.Phase57LowSource

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem pair911_formula (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing58 [a,b] k =
      [(a+1)%10+(5+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hr : (b+k)/10≤1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases he with he|he <;> simp [prefixFrame,closing58,digits,exitCarry,he]

private theorem pair911_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(5+(a+(b+k)/10)/10)=9)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=11) :
    (a=3 ∨ a=12) ∧ (b=8 ∨ b=17) := by
  have hr : (b+k)/10≤1 := by omega
  have hrc : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have haCases : a=3 ∨ a=12 := by
    rcases hl with hl|hl <;> rcases hh with hh|hh
    all_goals
      rw [hl] at hd
      rw [hh] at h0
      omega
  refine ⟨haCases,?_⟩
  rcases haCases with rfl|rfl
  · have hd := Nat.mod_add_div b 10
    have hbd : b/10=0 ∨ b/10=1 := by omega
    rcases hrc with hrc|hrc <;>
      simp only [hrc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
    all_goals
      rcases hbd with hbd|hbd <;> rw [hbd] at hd <;> omega
  · have hd := Nat.mod_add_div (b+1) 10
    have hbd : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
    rcases hrc with hrc|hrc <;>
      simp only [hrc,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
    all_goals
      rcases hbd with hbd|hbd <;> rw [hbd] at hd <;> omega

/-- The complete phase58 edge into9,11 has four possible source pairs.
The same actual finite remainder is retained. -/
theorem phase58_prefix911_sources (P T : List Nat)
    (h58 : Accept closing58 P (9::11::T)) :
    ∃ a b F, P=a::b::F ∧ bounded F ∧
      (a=3 ∨ a=12) ∧ (b=8 ∨ b=17) := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, P=a::b::F := by
    have hn := accepted_length closing58 P (9::11::T) (by decide) h58
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h58.1 a (by simp)
  have hb : b≤18 := h58.1 b (by simp)
  have bF : bounded F := fun v hv => h58.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := take_window_prefix closing58 [a,b] F
  have hw := h58.2.2.1
  change frameWindow closing58 ([a,b]++F)=[]++(9::11::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing58 [a,b] (exitCarry F.reverse 1)=[9,11] := by
    simpa [closing58] using hp.symm
  rw [pair911_formula a b _ ha hb hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨haCases,hbCases⟩ := pair911_scalar a b _ ha hb hk hp'.1 hp'.2.1
  exact ⟨a,b,F,rfl,bF,haCases,hbCases⟩

/-- Actual phases56/57 remove the source-head3 alternatives. -/
theorem first228_phase59_prefix911_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ b F, bounded F ∧ Q ((76*k.val+210)%228)=12::b::F ∧
      (b=8 ∨ b=17) := by
  let s : Nat := (76*k.val+210)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=58 := by dsimp [s]; omega
  have hr : (76*k.val+211)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he58 : Accept closing58 (Q s) (Q (s+1)) := by
    simpa only [hm,table58,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have ht : Q (s+1)=9::11::T := by simpa only [hr] using h59
  have he : Accept closing58 (Q s) (9::11::T) := by simpa only [ht] using he58
  obtain ⟨a,b,F,hP,bF,ha,hb⟩ := phase58_prefix911_sources (Q s) T he
  rcases ha with ha3|ha12
  · have h3 : Q ((76*k.val+210)%228)=3::b::F := by simpa only [ha3] using hP
    exact (first228_phase58_no_head3 Q h k (b::F) h3).elim
  · exact ⟨b,F,bF,by simpa only [ha12] using hP,hb⟩

#print axioms phase58_prefix911_sources
#print axioms first228_phase59_prefix911_source
end N228ClosingPrefix85
