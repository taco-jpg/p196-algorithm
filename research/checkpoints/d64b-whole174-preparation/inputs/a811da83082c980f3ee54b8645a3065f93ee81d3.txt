import P196.N228ClosingPrefix17415.FourthThirteen

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem exact_four_impossible :
    ∀ i j k : Fin 2, ∀ d : Fin 19,
      frameWindow closingEven
        [if i.val=0 then 1 else 10, if j.val=0 then 7 else 16,
         if k.val=0 then 5 else 14, d.val] ≠ [6,8,12,7,2] := by
  decide +kernel

/-- The actual even right border is retained, including the four-cell case. -/
theorem phase74_no_exact68127 (P : List Nat)
    (h : Accept closingEven P [6,8,12,7]) : False := by
  obtain ⟨a,b,c,A,rfl,ha,hb,hc⟩ := phase74_prefix6812_source P [7] h
  have hlen := accepted_length closingEven (a::b::c::A) [6,8,12,7] (by decide) h
  cases A with
  | nil => simp at hlen
  | cons d D =>
    have hD : D=[] := by
      apply List.length_eq_zero.mp
      simp only [List.length_cons,List.length_nil] at hlen
      omega
    subst D
    have hd : d≤18 := h.1 d (by simp)
    have hw : frameWindow closingEven [a,b,c,d]=[6,8,12,7,2] := by
      simpa [closingEven] using h.2.2.1
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
    · exact exact_four_impossible ⟨0,by decide⟩ ⟨0,by decide⟩ ⟨0,by decide⟩ ⟨d,by omega⟩ hw
    · exact exact_four_impossible ⟨0,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨d,by omega⟩ hw
    · exact exact_four_impossible ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨0,by decide⟩ ⟨d,by omega⟩ hw
    · exact exact_four_impossible ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨1,by decide⟩ ⟨d,by omega⟩ hw
    · exact exact_four_impossible ⟨1,by decide⟩ ⟨0,by decide⟩ ⟨0,by decide⟩ ⟨d,by omega⟩ hw
    · exact exact_four_impossible ⟨1,by decide⟩ ⟨0,by decide⟩ ⟨1,by decide⟩ ⟨d,by omega⟩ hw
    · exact exact_four_impossible ⟨1,by decide⟩ ⟨1,by decide⟩ ⟨0,by decide⟩ ⟨d,by omega⟩ hw
    · exact exact_four_impossible ⟨1,by decide⟩ ⟨1,by decide⟩ ⟨1,by decide⟩ ⟨d,by omega⟩ hw

/-- Every actual root beginning17,4,15 has physical fourth and fifth cells. -/
theorem literal_closing_prefix17415_has_two (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::T)) :
    ∃ v w U, T=v::w::U := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17415_cut Z T h75
  cases D with
  | nil => exact False.elim (phase74_no_exact68127 P h74)
  | cons d D =>
    rw [aligned_cons] at wD
    simp only [List.cons_append] at wD
    cases T with
    | nil => simp at wD
    | cons v V =>
      simp only [List.cons.injEq] at wD
      cases V with
      | nil =>
        have hn := congrArg List.length wD.2
        simp only [List.length_nil,List.length_append,List.length_singleton] at hn
        omega
      | cons w U => exact ⟨v,w,U,rfl⟩

theorem first228_prefix17415_has_two (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15]++T) :
    ∃ v w U, T=v::w::U := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  rw [hroot] at h75
  exact literal_closing_prefix17415_has_two (Q s) (Q (s+1)) T h74 h75

#print axioms phase74_no_exact68127
#print axioms literal_closing_prefix17415_has_two
#print axioms first228_prefix17415_has_two
end N228ClosingPrefix17415
