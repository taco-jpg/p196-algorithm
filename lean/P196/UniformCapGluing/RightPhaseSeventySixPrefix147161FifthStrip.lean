import P196.UniformCapGluing.RightPhaseSeventySixPrefix147161LateCarries
import P196.UniformCapGluing.RightWidthConservation

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The actual76 prefix[14,7,16,1] forces a fifth cell at every original
phase and restricts fifth76 to8,9,17,18, preserving the same-row carry
correlations. This extends the frozen late-carry endpoint; it is not a
complete D1 exclusion or a claim about the original196 orbit.
The six copied support declarations receive zero repeated credit.
-/
namespace N76RightPhaseSeventySixPrefix147161FifthStrip
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
open N76RightHighPairProjection
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem actual_high_value
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hH : f.highLeft0.length=1)
    (hn : P.length+1=f.targetLeft.length+n) (hz : n<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    highPairValue a q (exitCarry P l) (exitCarry T.reverse f.highIn)=coeff Z n := by
  have he := accepted_shifted_coefficient f P T Z a q l d v
    f.targetLeft.length n hH rfl hn hz hcap
  rw [reverse_exit] at he
  exact he

private theorem actual_suffix_bound
    (R : Nat → List Nat) (h : Right228 R 0) (t : Fin 228) (j : Nat) :
    exitCarry ((R t).drop j).reverse (tableFrame (t.val%76)).highIn≤1 := by
  have hb : bounded ((R t).drop j).reverse := by
    intro x hx
    have hm : x∈R t := List.mem_of_mem_drop (List.mem_reverse.mp hx)
    exact (h t t.isLt).1 x (by simp [hm])
  exact exit_bound _ _
    (table_shape _ (Nat.mod_lt _ (by decide))).highIn hb

private theorem split_five (V : List Nat) (hv : 5≤V.length) :
    V=coeff V 0::coeff V 1::coeff V 2::coeff V 3::coeff V 4::V.drop 5 := by
  match V with
  | a::b::c::d::e::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv
  | [_,_,_,_] => simp at hv

private theorem padded_five_bound
    (u : Nat) (V : List Nat) (hw : 5≤V.length) :
    6<([u,u]++V).length := by
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega

private theorem fifth_exit (V : List Nat) (hv : 5≤V.length) (hi : Nat) :
    exitCarry (V.drop 4).reverse hi=
      (coeff V 4+exitCarry (V.drop 5).reverse hi)/10 := by
  have tail : V.drop 4=coeff V 4::V.drop 5 := by
    rw [split_five V hv]
    rfl
  rw [tail,reverse_exit]

private theorem fifth_strip_cases
    (f q e g j : Nat) (bf : f≤18) (bg : g≤1) (bj : j≤1)
    (actual_exit : e=(f+g)/10)
    (output : q=f%10+1+e) (one : (q+j)/10=1) :
    (f=8 ∧ e=0 ∧ q=9 ∧ j=1) ∨
    (f=9 ∧ e=g ∧ q=10+g) ∨
    (f=17 ∧ e=1 ∧ q=9 ∧ j=1) ∨
    (f=18 ∧ e=1 ∧ q=10) := by
  have cf : f=0 ∨ f=1 ∨ f=2 ∨ f=3 ∨ f=4 ∨ f=5 ∨ f=6 ∨
      f=7 ∨ f=8 ∨ f=9 ∨ f=10 ∨ f=11 ∨ f=12 ∨ f=13 ∨
      f=14 ∨ f=15 ∨ f=16 ∨ f=17 ∨ f=18 := by omega
  have cg : g=0 ∨ g=1 := by omega
  have cj : j=0 ∨ j=1 := by omega
  rcases cf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cg with rfl|rfl <;> rcases cj with rfl|rfl <;>
    simp_all only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add] <;> simp_all

/-- The original76 branch forces a fifth-cell strip, with exact physical
drop5 carry correlations at76 and77. No independent width5 premise is used. -/
theorem right228_phase76_prefix147161_fifth_strip
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,4≤(R p).length)
    (a76 : coeff (R 76) 0=14) (b76 : coeff (R 76) 1=7)
    (c76 : coeff (R 76) 2=16) (d76 : coeff (R 76) 3=1) :
    let F := fun t : Nat => coeff (R t) 4
    let E := fun t : Nat =>
      exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
    let G := fun t : Nat =>
      exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
    (∀ p : Fin 228,5≤(R p).length) ∧
      ((F 76=8 ∧ E 76=0 ∧ F 77=9 ∧ G 77=1) ∨
       (F 76=9 ∧ E 76=G 76 ∧ F 77=10+G 76) ∨
       (F 76=17 ∧ E 76=1 ∧ F 77=9 ∧ G 77=1) ∨
       (F 76=18 ∧ E 76=1 ∧ F 77=10)) := by
  let F := fun t : Nat => coeff (R t) 4
  let E := fun t : Nat =>
    exitCarry ((R t).drop 4).reverse (tableFrame (t%76)).highIn
  let G := fun t : Nat =>
    exitCarry ((R t).drop 5).reverse (tableFrame (t%76)).highIn
  have late :=
    N76RightPhaseSeventySixPrefix147161LateCarries.right228_phase76_prefix147161_late_carries
      R h hw a76 b76 c76 d76
  have one77 : E 77=1 := late.1
  have one79 : E 79=1 := late.2.1
  have width79 : 5≤(R 79).length := by
    cases ht : (R 79).drop 4 with
    | nil =>
        have impossible := one79
        change exitCarry ((R 79).drop 4).reverse 0=1 at impossible
        simp [ht,exitCarry] at impossible
    | cons a T =>
        have lengthEq := congrArg List.length ht
        simp only [List.length_drop,List.length_cons] at lengthEq
        omega
  have hw5 : ∀ p : Fin 228,5≤(R p).length :=
    N76RightWidthConservation.right228_width_lower_of_phase
      R 0 h (79 : Fin 228) 5 width79
  have rel76 : E 76=(F 76+G 76)/10 :=
    fifth_exit (R 76) (hw5 (76 : Fin 228)) (tableFrame (76%76)).highIn
  have rel77 : E 77=(F 77+G 77)/10 :=
    fifth_exit (R 77) (hw5 (77 : Fin 228)) (tableFrame (77%76)).highIn
  have e76b : E 76≤1 := actual_suffix_bound R h (76 : Fin 228) 4
  have g76b : G 76≤1 := actual_suffix_bound R h (76 : Fin 228) 5
  have g77b : G 77≤1 := actual_suffix_bound R h (77 : Fin 228) 5
  have row76 := split_five (R 76) (hw5 (76 : Fin 228))
  rw [a76,b76,c76,d76] at row76
  change R 76=14::7::16::1::F 76::(R 76).drop 5 at row76
  have mem76 : F 76∈R 76 := by rw [row76]; simp
  have f76b : F 76≤18 := (h 76 (by decide)).1 (F 76) (by simp [mem76])
  have edge76 := h 76 (by decide)
  change Accept (rightFrame (tableFrame 0) 1 5 10)
    ([14,14]++R 76) ([10,10]++R 77) at edge76
  rw [row76] at edge76
  have fifth77 := actual_high_value (tableFrame 0) [14,14,14,7,16]
    ((R 76).drop 5) ([10,10]++R 77) 1 (F 76) 1 5 10 6 rfl rfl
    (padded_five_bound 10 (R 77) (hw5 (77 : Fin 228))) edge76
  change F 76%10+(1+(F 76+G 76)/10)%10=F 77 at fifth77
  have rem : (1+E 76)%10=1+E 76 := Nat.mod_eq_of_lt (by omega)
  rw [←rel76,rem] at fifth77
  have output77 : F 77=F 76%10+1+E 76 := by omega
  have carry77 : (F 77+G 77)/10=1 := by
    rw [←rel77,one77]
  exact ⟨hw5,fifth_strip_cases (F 76) (F 77) (E 76) (G 76) (G 77)
    f76b g76b g77b rel76 output77 carry77⟩

#print axioms right228_phase76_prefix147161_fifth_strip
end N76RightPhaseSeventySixPrefix147161FifthStrip
