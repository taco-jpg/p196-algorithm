import P196.N228RootSuffixCarry.CapFive

namespace N76RootSuffixCarry.RootFourGate
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

def bad1 : List (List Nat) := [[0,1,2,5],[1,1,2,5],[2,1,2,5],[3,1,2,5],[4,1,2,5],[5,1,2,5],[6,1,2,5],[7,1,2,5],[8,1,2,5],[9,1,2,5]]
def bad2 : List (List Nat) := [[0,2,4,10],[1,2,4,10],[2,2,4,10],[3,2,4,10],[4,2,4,10],[5,2,4,10],[6,2,4,10],[7,2,4,10],[8,2,4,10],[9,2,4,10],[9,3,4,10],[10,2,4,10],[11,2,4,10],[12,2,4,10],[13,2,4,10],[14,2,4,10],[15,2,4,10],[16,2,4,10],[17,2,4,10],[18,2,4,10]]
def bad3 : List (List Nat) := [[2,6,5],[3,6,5],[4,6,5],[5,6,5],[6,6,5],[7,6,5],[8,6,5],[9,6,5],[10,6,5],[11,6,5],[12,6,5],[12,7,5],[13,7,5]]
def bad4 : List (List Nat) := [[0,13,10],[1,13,10],[2,13,10],[3,13,10],[4,12,10],[4,13,10],[4,15,10],[5,12,10],[5,13,10],[5,15,10],[6,12,10],[6,15,10],[7,12,10],[7,15,10],[8,12,10],[9,12,10],[9,13,10],[10,12,10],[11,12,10],[12,12,10],[13,12,10],[14,12,10],[15,12,10],[16,12,10],[17,12,10],[18,12,10]]
def bad5 : List (List Nat) := [[2,4],[3,4],[3,5],[4,4],[4,5],[5,4],[5,5],[6,4],[6,5],[7,4],[7,5],[8,4],[8,5],[9,4],[9,5],[10,4],[10,7],[11,4],[11,7],[12,4],[12,7],[13,7]]
def bad6 : List (List Nat) := [[0,9],[0,15],[1,9],[1,15],[2,9],[2,15],[3,9],[3,15],[4,8],[4,9],[4,15],[5,8],[5,9],[5,15],[6,8],[6,10],[6,15],[7,8],[7,10],[7,15],[8,8],[8,10],[9,8],[9,9],[9,10],[9,11],[10,8],[10,10],[11,8],[11,10],[12,8],[12,10],[13,8],[13,10],[14,8],[14,10],[15,8],[15,10],[16,8],[16,10],[17,8],[17,10],[18,8],[18,10]]
def bad7 : List (List Nat) := []

theorem check0 : ∀ a : Fin 19, ∀ c : Fin 2,
    ¬ (a.val = 9 ∧ c.val = 1) →
    Good bad1 5 (evenTail [a.val,0,1,1,4] c.val 1 0) := by decide +kernel

theorem step0_bad (P Z : List Nat) (a : Nat)
    (hE : Accept f0 (P ++ [a,0,1,1,4]) Z)
    (hbad : ¬ (a = 9 ∧ exitCarry P 1 = 1)) : HasTail bad1 Z := by
  have raw := (accept0 (P ++ [a,0,1,1,4]) Z).mp hE
  have ha : a ≤ 18 := raw.1 a (by simp)
  have hc : exitCarry P 1 ≤ 1 := exit_bound P 1 (by decide)
    (fun x hx => raw.1 x (List.mem_append_left [a,0,1,1,4] hx))
  obtain ⟨W,hw⟩ := even_window_split P [0,1,1,4] a 1 1 0
    (3 + exitCarry (P ++ [a,0,1,1,4]).reverse 1)
  have he : W ++ evenTail [a,0,1,1,4] (exitCarry P 1) 1 0 = Z ++ [5] :=
    hw.symm.trans (by simpa only [Nat.zero_add] using raw.2)
  exact suffix_conclude W _ Z bad1 5 he
    (check0 ⟨a,by omega⟩ ⟨exitCarry P 1,by omega⟩ hbad)

theorem check1 : ∀ S ∈ bad1, S ≠ [] ∧
    ∀ c : Fin 2, Good bad2 10 (oddTail S c.val 5) := by decide +kernel
theorem step1 (Q Z : List Nat) (hE : Accept f1 Q Z)
    (ht : HasTail bad1 Q) : HasTail bad2 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check1 S hS
  have raw := (accept1 (P++S) Z).mp hE
  exact odd_step P S Z 1 5 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) bad2 hc.2

theorem check2 : ∀ S ∈ bad2, S ≠ [] ∧
    ∀ c : Fin 2, Good bad3 2 (evenTail S c.val 1 0) := by decide +kernel
theorem step2 (Q Z : List Nat) (hE : Accept f2 Q Z)
    (ht : HasTail bad2 Q) : HasTail bad3 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check2 S hS
  have raw := (accept2 (P++S) Z).mp hE
  exact even_step P S Z 0 1 0 (4+exitCarry (P++S).reverse 1) 2
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) bad3 hc.2

theorem check3 : ∀ S ∈ bad3, S ≠ [] ∧
    ∀ c : Fin 2, Good bad4 4 (oddTail S c.val 2) := by decide +kernel
theorem step3 (Q Z : List Nat) (hE : Accept f3 Q Z)
    (ht : HasTail bad3 Q) : HasTail bad4 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check3 S hS
  have raw := (accept3 (P++S) Z).mp hE
  exact odd_step P S Z 1 2 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) bad4 hc.2

theorem check4 : ∀ S ∈ bad4, S ≠ [] ∧
    ∀ c : Fin 2, Good bad5 5 (evenTail S c.val 0 4) := by decide +kernel
theorem step4 (Q Z : List Nat) (hE : Accept f4 Q Z)
    (ht : HasTail bad4 Q) : HasTail bad5 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check4 S hS
  have raw := (accept4 (P++S) Z).mp hE
  exact even_step P S Z 0 0 4 (1+exitCarry (P++S).reverse 0) 5
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) bad5 hc.2

theorem check5 : ∀ S ∈ bad5, S ≠ [] ∧
    ∀ c : Fin 2, Good bad6 10 (oddTail S c.val 5) := by decide +kernel
theorem step5 (Q Z : List Nat) (hE : Accept f5 Q Z)
    (ht : HasTail bad5 Q) : HasTail bad6 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check5 S hS
  have raw := (accept5 (P++S) Z).mp hE
  exact odd_step P S Z 1 5 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) bad6 hc.2

theorem check6 : ∀ S ∈ bad6, S ≠ [] ∧
    ∀ c : Fin 2, Good bad7 5 (evenTail S c.val 1 0) := by decide +kernel
theorem step6 (Q Z : List Nat) (hE : Accept f6 Q Z)
    (ht : HasTail bad6 Q) : HasTail bad7 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check6 S hS
  have raw := (accept6 (P++S) Z).mp hE
  exact even_step P S Z 0 1 0 (1+exitCarry (P++S).reverse 1) 5
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) bad7 hc.2

theorem no_literal_bad_root (Q : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : Q 0 = P ++ [a,0,1,1,4])
    (hbad : ¬ (a = 9 ∧ exitCarry P 1 = 1))
    (hE : ∀ t, t < 7 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0_bad P (Q 1) a
    (by simpa only [frame0_eq,hroot] using hE 0 (by decide)) hbad
  have h2 := step1 (Q 1) (Q 2) (by simpa only [frame1_eq] using hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (by simpa only [frame2_eq] using hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (by simpa only [frame3_eq] using hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (by simpa only [frame4_eq] using hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (by simpa only [frame5_eq] using hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (by simpa only [frame6_eq] using hE 6 (by decide)) h6
  obtain ⟨S,hS,_,_⟩ := h7
  exact List.not_mem_nil hS

theorem literal_root_four_gate (Q : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : Q 0 = P ++ [a,0,1,1,4])
    (hE : ∀ t, t < 7 → Accept (tableFrame t) (Q t) (Q (t+1))) :
    a = 9 ∧ exitCarry P 1 = 1 := by
  by_cases hg : a = 9 ∧ exitCarry P 1 = 1
  · exact hg
  · exact False.elim (no_literal_bad_root Q P a hroot hg hE)

theorem first228_root_four_gate (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat) (a : Nat)
    (hroot : Q (76*k.val) = P ++ [a,0,1,1,4]) :
    a = 9 ∧ exitCarry P 1 = 1 := by
  have hl := (literal_first228_iff_original Q).mpr h
  apply literal_root_four_gate (fun i => Q (76*k.val+i)) P a
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

theorem first228_cap_five_no_root_four (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat) (a : Nat)
    (hseven : (Q (76*k.val+7)).getLastD 0 = 5) :
    Q (76*k.val) ≠ P ++ [a,0,1,1,4] := by
  intro hroot
  have ha := (first228_root_four_gate Q h k P a hroot).1
  apply CapFive.first228_cap_five_no_root_tail Q h k P hseven
  simpa only [ha] using hroot

#print axioms no_literal_bad_root
#print axioms first228_root_four_gate
#print axioms first228_cap_five_no_root_four
end N76RootSuffixCarry.RootFourGate
