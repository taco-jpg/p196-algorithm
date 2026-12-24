import P196.N228RootSuffixObstruction.Bridge
import P196.N76LiteralBridge.PeriodicAdapter

namespace N76RootSuffixCarry
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76LiteralBridge MovingWall N76CycleLift

set_option Elab.async false
set_option maxHeartbeats 2000000

def tails1 : List (List Nat) := [[9,1,2,5]]
def tails2 : List (List Nat) := [[9,3,4,10],[18,2,4,10]]
def tails3 : List (List Nat) := [[11,6,5],[12,7,5],[13,7,5]]
def tails4 : List (List Nat) :=
  [[2,13,10],[3,13,10],[4,15,10],[5,15,10],[6,15,10],[7,15,10]]
def tails5 : List (List Nat) := [[6,5],[7,5],[10,7],[11,7],[12,7],[13,7]]
def tails6 : List (List Nat) :=
  [[0,15],[1,15],[2,15],[3,15],[4,15],[5,15],[6,15],[7,15],
   [12,10],[13,10],[14,10],[15,10]]
def tails7 : List (List Nat) := []

/-- The five-cell suffix is impossible when its actual inward carry is zero.
The first projection uses that actual carry, rather than an arbitrary port. -/
theorem step0_zero (P Z : List Nat)
    (hE : Accept f0 (P ++ [9,0,1,1,4]) Z) (hc : exitCarry P 1 = 0) :
    HasTail tails1 Z := by
  have raw := (accept0 (P ++ [9,0,1,1,4]) Z).mp hE
  obtain ⟨W,hw⟩ := even_window_split P [0,1,1,4] 9 1 1 0
    (3 + exitCarry (P ++ [9,0,1,1,4]).reverse 1)
  have he : W ++ evenTail [9,0,1,1,4] 0 1 0 = Z ++ [5] := by
    rw [hc] at hw
    exact hw.symm.trans (by simpa only [Nat.zero_add] using raw.2)
  exact suffix_conclude W _ Z tails1 5 he (by decide +kernel)

theorem check1 : ∀ S ∈ tails1, S ≠ [] ∧
    ∀ c : Fin 2, Good tails2 10 (oddTail S c.val 5) := by decide +kernel

theorem step1 (Q Z : List Nat) (hE : Accept f1 Q Z)
    (ht : HasTail tails1 Q) : HasTail tails2 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check1 S hS
  have raw := (accept1 (P++S) Z).mp hE
  exact odd_step P S Z 1 5 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) tails2 hc.2

theorem check2 : ∀ S ∈ tails2, S ≠ [] ∧
    ∀ c : Fin 2, Good tails3 2 (evenTail S c.val 1 0) := by decide +kernel

theorem step2 (Q Z : List Nat) (hE : Accept f2 Q Z)
    (ht : HasTail tails2 Q) : HasTail tails3 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check2 S hS
  have raw := (accept2 (P++S) Z).mp hE
  exact even_step P S Z 0 1 0 (4+exitCarry (P++S).reverse 1) 2
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) tails3 hc.2

theorem check3 : ∀ S ∈ tails3, S ≠ [] ∧
    ∀ c : Fin 2, Good tails4 4 (oddTail S c.val 2) := by decide +kernel

theorem step3 (Q Z : List Nat) (hE : Accept f3 Q Z)
    (ht : HasTail tails3 Q) : HasTail tails4 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check3 S hS
  have raw := (accept3 (P++S) Z).mp hE
  exact odd_step P S Z 1 2 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) tails4 hc.2

theorem check4 : ∀ S ∈ tails4, S ≠ [] ∧
    ∀ c : Fin 2, Good tails5 5 (evenTail S c.val 0 4) := by decide +kernel

theorem step4 (Q Z : List Nat) (hE : Accept f4 Q Z)
    (ht : HasTail tails4 Q) : HasTail tails5 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check4 S hS
  have raw := (accept4 (P++S) Z).mp hE
  exact even_step P S Z 0 0 4 (1+exitCarry (P++S).reverse 0) 5
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) tails5 hc.2

theorem check5 : ∀ S ∈ tails5, S ≠ [] ∧
    ∀ c : Fin 2, Good tails6 10 (oddTail S c.val 5) := by decide +kernel

theorem step5 (Q Z : List Nat) (hE : Accept f5 Q Z)
    (ht : HasTail tails5 Q) : HasTail tails6 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check5 S hS
  have raw := (accept5 (P++S) Z).mp hE
  exact odd_step P S Z 1 5 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) tails6 hc.2

theorem check6 : ∀ S ∈ tails6, S ≠ [] ∧
    ∀ c : Fin 2, Good tails7 5 (evenTail S c.val 1 0) := by decide +kernel

theorem step6 (Q Z : List Nat) (hE : Accept f6 Q Z)
    (ht : HasTail tails6 Q) : HasTail tails7 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check6 S hS
  have raw := (accept6 (P++S) Z).mp hE
  exact even_step P S Z 0 1 0 (1+exitCarry (P++S).reverse 1) 5
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) tails7 hc.2

theorem no_literal_seven_zero_carry (Q : Nat → List Nat) (P : List Nat)
    (hroot : Q 0 = P ++ [9,0,1,1,4]) (hc : exitCarry P 1 = 0)
    (hE : ∀ t, t < 7 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0_zero P (Q 1)
    (by simpa only [frame0_eq, hroot] using hE 0 (by decide)) hc
  have h2 := step1 (Q 1) (Q 2) (by simpa only [frame1_eq] using hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (by simpa only [frame2_eq] using hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (by simpa only [frame3_eq] using hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (by simpa only [frame4_eq] using hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (by simpa only [frame5_eq] using hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (by simpa only [frame6_eq] using hE 6 (by decide)) h6
  obtain ⟨S,hS,_,_⟩ := h7
  exact List.not_mem_nil hS

theorem literal_seven_five_tail_carry (Q : Nat → List Nat) (P : List Nat)
    (hroot : Q 0 = P ++ [9,0,1,1,4])
    (hE : ∀ t, t < 7 → Accept (tableFrame t) (Q t) (Q (t+1))) :
    exitCarry P 1 = 1 := by
  have e0 : Accept f0 (P ++ [9,0,1,1,4]) (Q 1) := by
    simpa only [frame0_eq, hroot] using hE 0 (by decide)
  have raw := (accept0 (P ++ [9,0,1,1,4]) (Q 1)).mp e0
  have hb : exitCarry P 1 ≤ 1 := exit_bound P 1 (by decide)
    (fun x hx => raw.1 x (List.mem_append_left [9,0,1,1,4] hx))
  by_cases hz : exitCarry P 1 = 0
  · exact False.elim (no_literal_seven_zero_carry Q P hroot hz hE)
  · omega

/-- A complete original seven-edge path ending in this five-cell suffix
forces the low carry entering the suffix to be one. -/
theorem original_seven_five_tail_carry (Q : Nat → List Nat) (P : List Nat)
    (hroot : Q 0 = P ++ [9,0,1,1,4])
    (hE : ∀ t, t < 7 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) :
    exitCarry P 1 = 1 := by
  apply literal_seven_five_tail_carry Q P hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

/-- The independently indexed roots of all three laps obey the actual carry
cut. No seam-word period, source width, or root mass class is assumed. -/
theorem first228_five_tail_low_carry (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat)
    (hroot : Q (76*k.val) = P ++ [9,0,1,1,4]) : exitCarry P 1 = 1 := by
  have hl := (literal_first228_iff_original Q).mpr h
  apply literal_seven_five_tail_carry (fun i => Q (76*k.val+i)) P
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm, Nat.mod_eq_of_lt ht, hz] using he

theorem first228_six_tail_first_ge_nine (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat) (a : Nat)
    (hroot : Q (76*k.val) = P ++ [a,9,0,1,1,4]) : 9 ≤ a := by
  have hc := first228_five_tail_low_carry Q h k (P ++ [a])
    (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hroot)
  have hl := (literal_first228_iff_original Q).mpr h
  have ht : 76*k.val < 228 := by omega
  have hbQ := (hl (76*k.val) ht).1
  have hb : exitCarry P 1 ≤ 1 := exit_bound P 1 (by decide) (by
    intro x hx
    apply hbQ x
    simpa only [Nat.mod_eq_of_lt ht, hroot] using
      List.mem_append_left [a,9,0,1,1,4] hx)
  simp only [exit_append, exitCarry] at hc
  omega

#print axioms no_literal_seven_zero_carry
#print axioms original_seven_five_tail_carry
#print axioms first228_five_tail_low_carry
#print axioms first228_six_tail_first_ge_nine
end N76RootSuffixCarry
