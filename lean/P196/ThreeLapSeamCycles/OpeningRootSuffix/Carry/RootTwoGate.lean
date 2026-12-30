import P196.ThreeLapSeamCycles.OpeningRootSuffix.Obstruction.Bridge
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N76RootSuffixCarry.RootTwoGate
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 4000000

def bad1 : List (List Nat) := [[4],[6],[7],[8],[9],[10],[11],[12],[13],[14]]
def bad2 : List (List Nat) := [[8],[9],[12],[13],[14],[15],[16],[17],[18]]
def bad3 : List (List Nat) := []

theorem check0 : ∀ a : Fin 19, ∀ c : Fin 2,
    ¬ (a.val = 1 ∨ a.val = 10) →
    Good bad1 5 (evenTail [a.val,4] c.val 1 0) := by decide +kernel

theorem step0_bad (P Z : List Nat) (a : Nat)
    (hE : Accept f0 (P ++ [a,4]) Z)
    (hbad : ¬ (a = 1 ∨ a = 10)) : HasTail bad1 Z := by
  have raw := (accept0 (P ++ [a,4]) Z).mp hE
  have ha : a ≤ 18 := raw.1 a (by simp)
  have hc : exitCarry P 1 ≤ 1 := exit_bound P 1 (by decide)
    (fun x hx => raw.1 x (List.mem_append_left [a,4] hx))
  obtain ⟨W,hw⟩ := even_window_split P [4] a 1 1 0
    (3 + exitCarry (P ++ [a,4]).reverse 1)
  have he : W ++ evenTail [a,4] (exitCarry P 1) 1 0 = Z ++ [5] :=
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

theorem no_literal_bad_root (Q : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : Q 0 = P ++ [a,4]) (hbad : ¬ (a = 1 ∨ a = 10))
    (hE : ∀ t, t < 3 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0_bad P (Q 1) a
    (by simpa only [frame0_eq,hroot] using hE 0 (by decide)) hbad
  have h2 := step1 (Q 1) (Q 2) (by simpa only [frame1_eq] using hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (by simpa only [frame2_eq] using hE 2 (by decide)) h2
  obtain ⟨S,hS,_,_⟩ := h3
  exact List.not_mem_nil hS

theorem literal_root_two_gate (Q : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : Q 0 = P ++ [a,4])
    (hE : ∀ t, t < 3 → Accept (tableFrame t) (Q t) (Q (t+1))) :
    a = 1 ∨ a = 10 := by
  by_cases hg : a = 1 ∨ a = 10
  · exact hg
  · exact False.elim (no_literal_bad_root Q P a hroot hg hE)

theorem original_three_root_two_gate (Q : Nat → List Nat) (P : List Nat) (a : Nat)
    (hroot : Q 0 = P ++ [a,4])
    (hE : ∀ t, t < 3 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) :
    a = 1 ∨ a = 10 := by
  apply literal_root_two_gate Q P a hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

theorem first228_root_two_gate (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat) (a : Nat)
    (hroot : Q (76*k.val) = P ++ [a,4]) : a = 1 ∨ a = 10 := by
  have hl := (literal_first228_iff_original Q).mpr h
  apply literal_root_two_gate (fun i => Q (76*k.val+i)) P a
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

/-- The delegated construction region permits exactly these four values.
The genuine opening-edge condition removes three, preserving ten. -/
theorem first228_region_zero_penult (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat) (a : Nat)
    (hroot : Q (76*k.val) = P ++ [a,4]) (ha : a ∈ [2,10,11,12]) : a = 10 := by
  rcases first228_root_two_gate Q h k P a hroot with h1 | h10
  · subst a
    simp at ha
  · exact h10

#print axioms no_literal_bad_root
#print axioms literal_root_two_gate
#print axioms original_three_root_two_gate
#print axioms first228_root_two_gate
#print axioms first228_region_zero_penult
end N76RootSuffixCarry.RootTwoGate
