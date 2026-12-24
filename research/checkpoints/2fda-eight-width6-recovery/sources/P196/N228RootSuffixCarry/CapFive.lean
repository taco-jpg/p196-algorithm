import P196.N228RootSuffixCarry.FiveTailCarry

namespace N76RootSuffixCarry.CapFive
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open N76LiteralBridge MovingWall N76CycleLift

set_option Elab.async false
set_option maxHeartbeats 2000000

def ctails1 : List (List Nat) := [[10,1,2,5]]
def ctails2 : List (List Nat) := [[0,3,4,10],[1,3,4,10]]
def ctails3 : List (List Nat) := [[3,7,5],[4,7,5]]
def ctails4 : List (List Nat) := [[6,14,10],[7,14,10],[8,14,10],[9,14,10]]
def ctails5 : List (List Nat) := [[4,6],[5,6],[11,6],[12,6],[13,6]]
def ctails6 : List (List Nat) :=
  [[2,13],[3,13],[4,13],[5,13],[6,13],[7,13],[8,12],[9,12],[10,12],[11,12]]
def ctails7 : List (List Nat) := [[6],[7],[8],[9],[10],[11]]

theorem step0_one (P Z : List Nat)
    (hE : Accept f0 (P ++ [9,0,1,1,4]) Z) (hc : exitCarry P 1 = 1) :
    HasTail ctails1 Z := by
  have raw := (accept0 (P ++ [9,0,1,1,4]) Z).mp hE
  obtain ⟨W,hw⟩ := even_window_split P [0,1,1,4] 9 1 1 0
    (3 + exitCarry (P ++ [9,0,1,1,4]).reverse 1)
  have he : W ++ evenTail [9,0,1,1,4] 1 1 0 = Z ++ [5] := by
    rw [hc] at hw
    exact hw.symm.trans (by simpa only [Nat.zero_add] using raw.2)
  exact suffix_conclude W _ Z ctails1 5 he (by decide +kernel)

theorem check1 : ∀ S ∈ ctails1, S ≠ [] ∧
    ∀ c : Fin 2, Good ctails2 10 (oddTail S c.val 5) := by decide +kernel
theorem step1 (Q Z : List Nat) (hE : Accept f1 Q Z)
    (ht : HasTail ctails1 Q) : HasTail ctails2 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check1 S hS
  have raw := (accept1 (P++S) Z).mp hE
  exact odd_step P S Z 1 5 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) ctails2 hc.2

theorem check2 : ∀ S ∈ ctails2, S ≠ [] ∧
    ∀ c : Fin 2, Good ctails3 2 (evenTail S c.val 1 0) := by decide +kernel
theorem step2 (Q Z : List Nat) (hE : Accept f2 Q Z)
    (ht : HasTail ctails2 Q) : HasTail ctails3 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check2 S hS
  have raw := (accept2 (P++S) Z).mp hE
  exact even_step P S Z 0 1 0 (4+exitCarry (P++S).reverse 1) 2
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) ctails3 hc.2

theorem check3 : ∀ S ∈ ctails3, S ≠ [] ∧
    ∀ c : Fin 2, Good ctails4 4 (oddTail S c.val 2) := by decide +kernel
theorem step3 (Q Z : List Nat) (hE : Accept f3 Q Z)
    (ht : HasTail ctails3 Q) : HasTail ctails4 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check3 S hS
  have raw := (accept3 (P++S) Z).mp hE
  exact odd_step P S Z 1 2 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) ctails4 hc.2

theorem check4 : ∀ S ∈ ctails4, S ≠ [] ∧
    ∀ c : Fin 2, Good ctails5 5 (evenTail S c.val 0 4) := by decide +kernel
theorem step4 (Q Z : List Nat) (hE : Accept f4 Q Z)
    (ht : HasTail ctails4 Q) : HasTail ctails5 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check4 S hS
  have raw := (accept4 (P++S) Z).mp hE
  exact even_step P S Z 0 0 4 (1+exitCarry (P++S).reverse 0) 5
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) ctails5 hc.2

theorem check5 : ∀ S ∈ ctails5, S ≠ [] ∧
    ∀ c : Fin 2, Good ctails6 10 (oddTail S c.val 5) := by decide +kernel
theorem step5 (Q Z : List Nat) (hE : Accept f5 Q Z)
    (ht : HasTail ctails5 Q) : HasTail ctails6 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check5 S hS
  have raw := (accept5 (P++S) Z).mp hE
  exact odd_step P S Z 1 5 (by decide) raw.1
    (by simpa only [Nat.reduceMul] using raw.2.2) ctails6 hc.2

theorem check6 : ∀ S ∈ ctails6, S ≠ [] ∧
    ∀ c : Fin 2, Good ctails7 5 (evenTail S c.val 1 0) := by decide +kernel
theorem step6 (Q Z : List Nat) (hE : Accept f6 Q Z)
    (ht : HasTail ctails6 Q) : HasTail ctails7 Z := by
  obtain ⟨S,hS,P,rfl⟩ := ht
  have hc := check6 S hS
  have raw := (accept6 (P++S) Z).mp hE
  exact even_step P S Z 0 1 0 (1+exitCarry (P++S).reverse 1) 5
    (by decide) raw.1 hc.1 (by simpa only [Nat.zero_add] using raw.2) ctails7 hc.2

theorem literal_seven_five_tail_last (Q : Nat → List Nat) (P : List Nat)
    (hroot : Q 0 = P ++ [9,0,1,1,4])
    (hE : ∀ t, t < 7 → Accept (tableFrame t) (Q t) (Q (t+1))) :
    (Q 7).getLastD 0 ∈ [6,7,8,9,10,11] := by
  have hc := N76RootSuffixCarry.literal_seven_five_tail_carry Q P hroot hE
  have h1 := step0_one P (Q 1)
    (by simpa only [frame0_eq, hroot] using hE 0 (by decide)) hc
  have h2 := step1 (Q 1) (Q 2) (by simpa only [frame1_eq] using hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (by simpa only [frame2_eq] using hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (by simpa only [frame3_eq] using hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (by simpa only [frame4_eq] using hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (by simpa only [frame5_eq] using hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (by simpa only [frame6_eq] using hE 6 (by decide)) h6
  obtain ⟨S,hS,R,hQ⟩ := h7
  have hgood : ∀ S ∈ ctails7, ∀ R : List Nat,
      (R ++ S).getLastD 0 ∈ [6,7,8,9,10,11] := by
    intro S hS R
    simp [ctails7] at hS
    rcases hS with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp
  rw [hQ]
  exact hgood S hS R

theorem original_seven_five_tail_last (Q : Nat → List Nat) (P : List Nat)
    (hroot : Q 0 = P ++ [9,0,1,1,4])
    (hE : ∀ t, t < 7 → mwedgeOK 10 (localEdge t (Q t) (Q (t+1))) = true) :
    (Q 7).getLastD 0 ∈ [6,7,8,9,10,11] := by
  apply literal_seven_five_tail_last Q P hroot
  intro t ht
  exact (table_accept_iff_original t (by omega) _ _).mpr (hE t ht)

theorem first228_five_tail_seventh_last (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat)
    (hroot : Q (76*k.val) = P ++ [9,0,1,1,4]) :
    (Q (76*k.val+7)).getLastD 0 ∈ [6,7,8,9,10,11] := by
  have hl := (literal_first228_iff_original Q).mpr h
  apply literal_seven_five_tail_last (fun i => Q (76*k.val+i)) P
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm, Nat.mod_eq_of_lt ht, hz] using he

/-- In particular the cap9 construction's phase7 last coefficient5 excludes
this entire lap-root five-cell suffix, independent of the preceding digit. -/
theorem first228_cap_five_no_root_tail (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (P : List Nat)
    (hseven : (Q (76*k.val+7)).getLastD 0 = 5) :
    Q (76*k.val) ≠ P ++ [9,0,1,1,4] := by
  intro hroot
  have hg := first228_five_tail_seventh_last Q h k P hroot
  rw [hseven] at hg
  simp at hg

#print axioms original_seven_five_tail_last
#print axioms first228_five_tail_seventh_last
#print axioms first228_cap_five_no_root_tail
end N76RootSuffixCarry.CapFive
