import P196.Boundaries.Seam76.Leading11Chain.PhaseFifteenReset

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- The complete retained output for prefix11,9 and an actual inward high
carry1. It retains every normalized coefficient and the right border sum. -/
def fifteenInwardOut (B : List Nat) : List Nat :=
  0 :: List.zipWith (· + ·) ((norm 10 B 1).1 ++ [5+(norm 10 B 1).2])
    ((norm 10 B.reverse 0).1.reverse ++ [5])

/-- A genuine source normalization premise, not an independently assigned
carry. This extends the old fixed third coefficient10 reset. -/
theorem phase15_actual_inward_accepted (B : List Nat)
    (hB : ∀ x ∈ B, x≤18) (hin : (norm 10 B.reverse 0).2=1) :
    mwedgeOK 10 (localEdge 15 ([11,9] ++ B) (fifteenInwardOut B))=true := by
  let c := (norm 10 B 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
  have hlo : norm 10 ([11,9] ++ B) 0=
      ([1,0] ++ (norm 10 B 1).1,c) := rfl
  have hhi : norm 10 ([11,9] ++ B).reverse 0=
      ((norm 10 B.reverse 0).1 ++ [0,2],1) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,List.append_assoc]
    rw [norm_append,hin]
    rfl
  have hf := frames_checked ⟨15,by decide⟩
  have hl : lowInlet 15=0 := congrArg Frame.lowIn hf
  have hi : highInlet 15 0=0 := congrArg Frame.highIn hf
  have hp : prefixMatches 15 1 := of_decide_eq_true (congrArg Frame.prefix1 hf)
  have hhl : highLeft 15 1=[] := congrArg Frame.highLeft1 hf
  have htl : targetLeft 15=[3] := congrArg Frame.targetLeft hf
  have htr : targetRight 15=[] := congrArg Frame.targetRight hf
  have c01 : c=0 ∨ c=1 := by omega
  have hhead : lowHead 15 c=[5+c] := by
    rcases c01 with h0 | h1
    · simpa only [h0] using congrArg Frame.lowHead0 hf
    · simpa only [h1] using congrArg Frame.lowHead1 hf
  have hright : highRight 15 c=[5] := by
    rcases c01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highRight0 hf
    · simpa only [h1] using congrArg Frame.highRight1 hf
  have hs0 : suffixMatches 15 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have hs1 : suffixMatches 15 1 := of_decide_eq_true (congrArg Frame.suffix1 hf)
  have hs : suffixMatches 15 c := by
    rcases c01 with h0 | h1
    · simpa only [h0] using hs0
    · simpa only [h1] using hs1
  have hQ : ∀ x ∈ [11,9] ++ B, x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl) | hx
    · decide
    · decide
    · exact hB x hx
  have hw : middleWindow 15 ([11,9] ++ B)=3 :: fifteenInwardOut B := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hi]
    rw [hlo,hhi]
    simp [hhl,hhead,hright,fifteenInwardOut,c,List.reverse_append,List.append_assoc]
  apply (localEdge_iff_window_variable 15 (by decide) _ _ hQ).mpr
  change prefixMatches 15 (seamHigh 15 ([11,9] ++ B)).2 ∧
    middleWindow 15 ([11,9] ++ B)=targetMiddle 15 (fifteenInwardOut B) ∧
    suffixMatches 15 (seamLow 15 ([11,9] ++ B)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hi,hhi,Prod.snd] using hp
  · simpa only [targetMiddle,htl,htr,List.append_nil,List.cons_append,List.nil_append] using hw
  · simpa only [seamLow,hl,hlo,Prod.snd] using hs

/-- Any third coefficient10..18 supplies the physical inward reset. -/
theorem phase15_high_third_accepted (q : Nat) (A : List Nat)
    (hq0 : 10≤q) (hq1 : q≤18) (hA : ∀ x ∈ A, x≤18) :
    mwedgeOK 10 (localEdge 15 ([11,9,q] ++ A) (fifteenInwardOut (q :: A)))=true := by
  have he := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hin : (norm 10 (q :: A).reverse 0).2=1 := by
    simp only [List.reverse_cons,norm_append,norm,Prod.snd]
    omega
  apply phase15_actual_inward_accepted (q :: A) _ hin
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hq1
  · exact hA x hx

/-- If its actual low exit is0, the full output ends10 and is bounded. -/
theorem fifteen_inward_zero_tail10 (B : List Nat) (hB : ∀ x ∈ B, x≤18)
    (hzero : (norm 10 B 1).2=0) :
    ∃ D, (∀ x ∈ D, x≤18) ∧ fifteenInwardOut B=D ++ [10] := by
  let R := List.zipWith (· + ·) (norm 10 B 1).1 (norm 10 B.reverse 0).1.reverse
  let D := 0 :: R
  have hR : ∀ x ∈ R, x≤18 := by
    intro x hx
    change x ∈ List.zipWith (· + ·) _ _ at hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have ha' := norm_digit_lt 10 (by decide) B 1 a ha
    have hb' := norm_digit_lt 10 (by decide) B.reverse 0 b (List.mem_reverse.mp hb)
    change a+b=x at hx
    omega
  have hD : ∀ x ∈ D, x≤18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hR x hx
  refine ⟨D,hD,?_⟩
  unfold fifteenInwardOut
  rw [hzero,List.zipWith_append (by simp [norm_length])]
  simp [D,R]

#print axioms phase15_actual_inward_accepted
#print axioms phase15_high_third_accepted
#print axioms fifteen_inward_zero_tail10

end N76FlexibleCaps
