import P196.ThreeLapSeamCycles.OpeningRootSuffix.Obstruction.Bridge
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N76RootSuffixCarry.RootTenGate
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

def bad1 : List (List Nat) := [[0,5],[1,5],[3,5],[5,5],[7,5],[8,5],[9,5],[10,5]]
def bad2 : List (List Nat) := [[0,10],[0,11],[1,10],[1,11],[2,10],[3,10],[6,10],[7,10],[9,11],[10,10],[11,10],[14,10],[15,10],[16,10],[17,10],[18,10]]
def bad3 : List (List Nat) := [[1],[2],[3],[4],[6],[7],[8],[9],[10]]
def bad4 : List (List Nat) := [[2],[3],[4],[5],[6],[7],[8],[9],[12],[13],[14],[15],[16],[17],[18]]
def bad5 : List (List Nat) := []

theorem check0 : ∀ a : Fin 19, ∀ c : Fin 2,
    ¬ (a.val ∈ [1,3,5,10,12,14]) →
    Good bad1 5 (evenTail [a.val,10,4] c.val 1 0) := by decide +kernel

theorem step0_bad (P Z : List Nat) (a : Nat)
    (hE : Accept f0 (P ++ [a,10,4]) Z)
    (hbad : ¬ (a ∈ [1,3,5,10,12,14])) : HasTail bad1 Z := by
  have raw := (accept0 (P ++ [a,10,4]) Z).mp hE
  have ha : a ≤ 18 := raw.1 a (by simp)
  have hc : exitCarry P 1 ≤ 1 := exit_bound P 1 (by decide)
    (fun x hx => raw.1 x (List.mem_append_left [a,10,4] hx))
  obtain ⟨W,hw⟩ := even_window_split P [10,4] a 1 1 0
    (3 + exitCarry (P ++ [a,10,4]).reverse 1)
  have he : W ++ evenTail [a,10,4] (exitCarry P 1) 1 0 = Z ++ [5] :=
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

theorem no_literal_bad_root (Q : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : Q 0 = P ++ [a,10,4]) (hbad : ¬ (a ∈ [1,3,5,10,12,14]))
    (hE : ∀ t, t < 5 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0_bad P (Q 1) a
    (by simpa only [frame0_eq,hroot] using hE 0 (by decide)) hbad
  have h2 := step1 (Q 1) (Q 2) (by simpa only [frame1_eq] using hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (by simpa only [frame2_eq] using hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (by simpa only [frame3_eq] using hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (by simpa only [frame4_eq] using hE 4 (by decide)) h4
  obtain ⟨S,hS,_,_⟩ := h5
  exact List.not_mem_nil hS

theorem literal_root_ten_gate (Q : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : Q 0 = P ++ [a,10,4])
    (hE : ∀ t, t < 5 → Accept (tableFrame t) (Q t) (Q (t+1))) :
    a ∈ [1,3,5,10,12,14] := by
  by_cases hg : a ∈ [1,3,5,10,12,14]
  · exact hg
  · exact False.elim (no_literal_bad_root Q P a hroot hg hE)

theorem original_five_root_ten_gate (Q : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : Q 0 = P ++ [a,10,4])
    (hE : ∀ t, t < 5 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) :
    a ∈ [1,3,5,10,12,14] := by
  apply literal_root_ten_gate Q P a hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

theorem first228_root_ten_gate (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat) (a : Nat)
    (hroot : Q (76*k.val) = P ++ [a,10,4]) : a ∈ [1,3,5,10,12,14] := by
  have hl := (literal_first228_iff_original Q).mpr h
  apply literal_root_ten_gate (fun i => Q (76*k.val+i)) P a
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he


#print axioms no_literal_bad_root
#print axioms literal_root_ten_gate
#print axioms original_five_root_ten_gate
#print axioms first228_root_ten_gate
end N76RootSuffixCarry.RootTenGate
