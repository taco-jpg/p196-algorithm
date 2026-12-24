import P196.N228RootPrefix17415.First228
import P196.N228ClosingPrefix17415.FourthThirteen
import P196.N228ClosingPrefix17415.FourthFive
import P196.N228ClosingPrefix17415.ShortShape
import P196.N228ClosingPrefix17415.StrictEven

namespace N228RootPrefix17415
open N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Necessary pairs after combining the actual opening and closing edges.
No listed pair is asserted to be attainable. -/
def closingCompatiblePairs : List (Nat × Nat) :=
  [(4,9),(4,18),(5,0),(5,1),(14,9),(14,10),(18,14),(18,15),(18,16)]

theorem first228_fifth_pair_mem_nine (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (a b : Nat) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15,a,b]++T) :
    (a,b) ∈ closingCompatiblePairs := by
  have hm := first228_fifth_pair_mem Q h k a b T hroot
  have hm' := hm
  simp only [allowedFifthPairs,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at hm'
  have hb4 : b≠4 := by omega
  have h13 : a=13 → b≤9 := by
    intro ha
    have hx : Q (76*k.val)=[17,4,15,13]++(b::T) := by simpa [ha] using hroot
    obtain ⟨w,U,hT,hw⟩ := first228_prefix1741513_shape Q h k (b::T) hx
    simp only [List.cons.injEq] at hT
    omega
  have h5 : a=5 → b=0 ∨ b=1 ∨ b=9 := by
    intro ha
    have hx : Q (76*k.val)=[17,4,15,5]++(b::T) := by simpa [ha] using hroot
    obtain ⟨w,U,hT,hw⟩ := first228_prefix174155_shape Q h k (b::T) hx
    simp only [List.cons.injEq] at hT
    omega
  have h14 : a=14 → 8<b := by
    intro ha
    have hx : Q (76*k.val)=[17,4,15,2*7,b]++T := by simpa [ha] using hroot
    have hb := first228_prefix17415_even_strict Q h k 7 b T
      (by decide) (by decide) hb4 hx
    omega
  have h18 : a=18 → 12<b := by
    intro ha
    have hx : Q (76*k.val)=[17,4,15,2*9,b]++T := by simpa [ha] using hroot
    have hb := first228_prefix17415_even_strict Q h k 9 b T
      (by decide) (by decide) hb4 hx
    omega
  simp only [closingCompatiblePairs,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq]
  omega

/-- Every finite actual root in this prefix family has two further cells,
and their pair belongs to the nine remaining necessary cases. -/
theorem first228_prefix17415_nine_pairs (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15]++T) :
    ∃ a b U, T=a::b::U ∧ (a,b) ∈ closingCompatiblePairs := by
  obtain ⟨a,b,U,rfl⟩ := first228_prefix17415_has_two Q h k T hroot
  refine ⟨a,b,U,rfl,?_⟩
  exact first228_fifth_pair_mem_nine Q h k a b U (by simpa using hroot)


/-- The closing odd edge cannot end at a fifth coefficient other than4 or5. -/
theorem first228_fifth_not_terminal (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (a b : Nat) (T : List Nat) (hb4 : b≠4) (hb5 : b≠5)
    (hroot : Q (76*k.val)=[17,4,15,a,b]++T) :
    ∃ c U, T=c::U := by
  cases T with
  | cons c U => exact ⟨c,U,rfl⟩
  | nil =>
    have hl := (literal_first228_iff_original Q).mpr h
    let s : Nat := (76*k.val+227)%228
    have hs : s<228 := Nat.mod_lt _ (by decide)
    have hm : s%76=75 := by dsimp [s]; omega
    have hz : (s+1)%228=76*k.val := by dsimp [s]; omega
    have he := hl s hs
    have h75 : Accept closingOdd (Q s) (Q (76*k.val)) := by
      simpa only [hm,table75,Nat.mod_eq_of_lt hs,hz] using he
    rw [hroot] at h75
    obtain ⟨D,hD,bD,gD,wD⟩ :=
      phase75_prefix17415_cut (Q s) [a,b] (by simpa using h75)
    have hb := exit_bound D 0 (by decide) bD
    have ht := congrArg (fun A : List Nat => A.reverse.headD 0) wD
    have hv : b=4+exitCarry D 0 := by
      simpa [List.reverse_append] using ht
    omega

/-- Each remaining necessary pair has a physical sixth cell bounded by18. -/
theorem first228_prefix17415_six_cells (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15]++T) :
    ∃ a b c U, T=a::b::c::U ∧ (a,b) ∈ closingCompatiblePairs ∧ c≤18 := by
  obtain ⟨a,b,V,rfl,hab⟩ := first228_prefix17415_nine_pairs Q h k T hroot
  have hb4 : b≠4 := by
    simp only [closingCompatiblePairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hab
    omega
  have hb5 : b≠5 := by
    simp only [closingCompatiblePairs,List.mem_cons,List.not_mem_nil,
      or_false,Prod.mk.injEq] at hab
    omega
  have hr : Q (76*k.val)=[17,4,15,a,b]++V := by simpa using hroot
  obtain ⟨c,U,rfl⟩ := first228_fifth_not_terminal Q h k a b V hb4 hb5 hr
  have he := first228_edges45 Q h k 0 (by decide)
  have hr' : Q (76*k.val)=[17,4,15,a,b,c]++U := by simpa using hroot
  have hc : c≤18 := he.1 c (by simpa only [Nat.add_zero,hr'] using
    (show c ∈ [17,4,15,a,b,c]++U from by simp))
  exact ⟨a,b,c,U,rfl,hab,hc⟩

#print axioms first228_fifth_pair_mem_nine
#print axioms first228_prefix17415_nine_pairs
#print axioms first228_fifth_not_terminal
#print axioms first228_prefix17415_six_cells
end N228RootPrefix17415
