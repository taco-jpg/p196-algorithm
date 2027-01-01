import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFourteenPrefix
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseSixteenPrefix

/-! A same-word second-cell consequence of the surviving phase15 head9.
The complete phase14 and phase16 maps, including terminal16, are retained. -/
namespace UniformCapLeftTailDynamics.PhaseFifteenNineSecond
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenPrefix PhaseSixteenPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem phase14_seam_nine (u r c : Nat)
    (hu : u=4 ∨ u=13) (hr : r≤18) (hc : c≤1)
    (he : (r+u/10)%10+(u+(r+c)/10)%10=9) :
    r=5 ∨ r=14 := by
  have hq : (r+c)/10≤1 := by omega
  rcases hu with rfl|rfl
  · have hm : (4+(r+c)/10)%10=4+(r+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [show (4:Nat)/10=0 by decide,Nat.add_zero,hm] at he
    by_cases hl : r<10
    · rw [Nat.mod_eq_of_lt hl] at he
      have hr5 : r≤5 := by omega
      have hz : (r+c)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hz] at he
      exact Or.inl (by omega)
    · have hq1 : (r+c)/10=1 := by omega
      have hrm : r%10=r-10 := by omega
      rw [hq1,hrm] at he
      exact Or.inr (by omega)
  · have hm : (13+(r+c)/10)%10=3+(r+c)/10 := by omega
    rw [show (13:Nat)/10=1 by decide,hm] at he
    by_cases hl : r<10
    · by_cases h9 : r=9
      · subst r
        change 0+(3+(9+c)/10)=9 at he
        omega
      · have hr8 : r≤8 := by omega
        have hz : (r+c)/10=0 := Nat.div_eq_of_lt (by omega)
        have hrm : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
        rw [hz,hrm] at he
        exact Or.inl (by omega)
    · have hq1 : (r+c)/10=1 := by omega
      have hrm : (r+1)%10=r-9 := by omega
      rw [hq1,hrm] at he
      exact Or.inr (by omega)

private theorem phase14_next_le_fifteen (U : List Nat) (x : Nat) (X : List Nat)
    (hU : bounded U) (hu : U.headD 0=4 ∨ U.headD 0=13)
    (hmap : phase14Prefix U=(11::9::x::X)++[16]) : x≤15 := by
  cases U with
  | nil => simp at hu
  | cons u P =>
    have huv : u=4 ∨ u=13 := by
      simpa only [List.headD_cons] using hu
    cases P with
    | nil =>
      have hn : 2=X.length+4 := by
        simpa [phase14Prefix,digits,exitCarry,Nat.add_assoc,
          Nat.add_comm,Nat.add_left_comm] using congrArg List.length hmap
      omega
    | cons r T =>
      cases T with
      | nil =>
        have hn : 3=X.length+4 := by
          simpa [phase14Prefix,digits,exitCarry,Nat.add_assoc,
            Nat.add_comm,Nat.add_left_comm] using congrArg List.length hmap
        omega
      | cons t Z =>
        have hr : r≤18 := hU r (by simp)
        have hT : bounded (t::Z) := by
          intro y hy
          exact hU y (List.mem_cons_of_mem u (List.mem_cons_of_mem r hy))
        let c := exitCarry (t::Z).reverse 0
        have hc : c≤1 := exit_bound (t::Z).reverse 0 (by decide)
          (fun y hy => hT y (List.mem_reverse.mp hy))
        have hq : exitCarry (r::t::Z).reverse 0=(r+c)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry,c]
        have hhi :
            (digits (u::r::t::Z).reverse 0).reverse=
              (u+exitCarry (r::t::Z).reverse 0)%10::
                (r+c)%10::(digits (t::Z).reverse 0).reverse := by
          simp only [List.reverse_cons,digits_append,digits,
            List.reverse_append,List.reverse_cons,List.reverse_nil,
            List.nil_append,List.singleton_append,c]
        have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
        have he : (r+u/10)%10+(u+(r+c)/10)%10=9 := by
          simpa only [phase14Prefix,hhi,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
            Nat.add_zero,hq] using hh
        have hh2 := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
        have he2 : (t+(r+u/10)/10)%10+(r+c)%10=x := by
          simpa only [phase14Prefix,hhi,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
            Nat.add_zero] using hh2
        have hlow : (t+(r+u/10)/10)%10≤9 := by omega
        have hs := phase14_seam_nine u r c huv hr hc he
        have hhigh : (r+c)%10≤6 := by
          rcases hs with h5|h14
          · have hm : (5+c)%10=5+c := Nat.mod_eq_of_lt (by omega)
            rw [h5,hm]
            omega
          · have hm : (14+c)%10=4+c := by omega
            rw [h14,hm]
            omega
        omega

private theorem phase16_high_second (r q : Nat)
    (hr : r≤18) (hq : q≤1)
    (he : 9≤r%10+(r+q)/10) : r=9 ∨ r=18 := by
  by_cases hl : r<10
  · rw [Nat.mod_eq_of_lt hl] at he
    by_cases h8 : r≤8
    · have hz : (r+q)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hz] at he
      omega
    · exact Or.inl (by omega)
  · have hq1 : (r+q)/10=1 := by omega
    have hm : r%10=r-10 := by omega
    rw [hq1,hm] at he
    exact Or.inr (by omega)

private theorem aligned_nine_or_eighteen (x c r : Nat)
    (hx : x≤18) (hc : c≤1) (hcarry : (x+c)/10=1)
    (he : r=(x+1)%10+(x+c)%10) (hr : r=9 ∨ r=18) :
    (x=14 ∧ c=0) ∨ (x=18 ∧ c=1) := by
  have hx9 : 9≤x := by omega
  by_cases h9 : x=9
  · subst x
    have hc1 : c=1 := by omega
    rw [hc1] at he
    change r=0+0 at he
    rcases hr with hr|hr <;> omega
  · have hx10 : 10≤x := by omega
    have hm1 : (x+1)%10=x-9 := by omega
    have hm2 : (x+c)%10=x+c-10 := by omega
    rw [hm1,hm2] at he
    rcases hr with h9|h18
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

/-- The same full phase14 image excludes the second-cell18 alternative
forced by phase16. Both reverse carries are actual word exits. -/
theorem phase14_sixteen_head_nine_second
    (U B D E : List Nat)
    (hU : bounded U) (hB : bounded B) (hD : bounded D) (hE : bounded E)
    (hu : U.headD 0=4 ∨ U.headD 0=13) (hb : B.headD 0=9)
    (hBtail : exitCarry B.tail.reverse 1=1)
    (hmap14 : phase14Prefix U=(11::B)++[16])
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hEform : E=phase16Prefix D)
    (hEtail : exitCarry E.tail.reverse 1=1) :
    ∃ X, B=9::14::X ∧ bounded X ∧ exitCarry X.reverse 1=0 := by
  cases B with
  | nil =>
    change (0:Nat)=9 at hb
    exact False.elim ((by decide : (0:Nat)≠9) hb)
  | cons b C =>
    have hb9 : b=9 := by simpa only [List.headD_cons] using hb
    subst b
    change exitCarry C.reverse 1=1 at hBtail
    cases C with
    | nil =>
      have hDnil : D=[0] := by
        simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]
          using hDform
      have hEsmall : E=[3,5] := by
        simpa [hDnil,phase16Prefix,digits,exitCarry] using hEform
      rw [hEsmall] at hEtail
      change (0:Nat)=1 at hEtail
      exact False.elim ((by decide : (0:Nat)≠1) hEtail)
    | cons x X =>
      have hx : x≤18 := hB x (by simp)
      have hX : bounded X := by
        intro y hy
        exact hB y (List.mem_cons_of_mem 9 (List.mem_cons_of_mem x hy))
      let c := exitCarry X.reverse 1
      have hc : c≤1 := exit_bound X.reverse 1 (by decide)
        (by simpa [bounded] using hX)
      have hcarry : (x+c)/10=1 := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hBtail
      have hforward : (x+1)/10=1 := by omega
      let r := (x+1)%10+(x+c)%10
      let R := N152CarrySeparation.NeutralRunInverse.aligned X 1 1
      let q := exitCarry R.reverse 1
      let d := (r+q)/10
      have hDword : D=0::r::R := by
        simpa only [aligned_cons,hBtail,hforward,exitCarry,
          Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.zero_add]
          using hDform
      have hr : r≤18 := hD r (by rw [hDword]; simp)
      have hR : bounded R := by
        intro y hy
        exact hD y (by rw [hDword]; simp [hy])
      have hq : q≤1 := exit_bound R.reverse 1 (by decide)
        (by simpa [bounded] using hR)
      have hd : d≤1 := by dsimp only [d]; omega
      have hdm : d%10=d := Nat.mod_eq_of_lt (by omega)
      have hdq : d/10=0 := Nat.div_eq_of_lt (by omega)
      have hhi :
          (digits (0::r::R).reverse 1).reverse=
            d%10::(r+q)%10::(digits R.reverse 1).reverse := by
        simp only [List.reverse_cons,digits_append,digits,
          List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.singleton_append,exit_append,exitCarry,
          Nat.zero_add,q,d]
      have hrev : exitCarry (0::r::R).reverse 1=0 := by
        simp only [List.reverse_cons,exit_append,exitCarry,Nat.zero_add]
        change d/10=0
        exact hdq
      let F := List.zipWith (·+·)
        (digits R (r/10)++[4+exitCarry R (r/10)])
        ((r+q)%10::(digits R.reverse 1).reverse)
      have hEword : E=3::(r%10+d)::F := by
        rw [hEform,hDword]
        simp only [phase16Prefix,hhi,hrev,digits,exitCarry,
          List.cons_append,List.zipWith_cons_cons,Nat.zero_add,
          Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd,hdm,F]
      have hF : bounded F := by
        intro y hy
        exact hE y (by rw [hEword]; simp [hy])
      have hf := exit_bound F.reverse 1 (by decide)
        (by simpa [bounded] using hF)
      have he : (r%10+d+exitCarry F.reverse 1)/10=1 := by
        simpa only [hEword,List.tail_cons,List.reverse_cons,exit_append,exitCarry]
          using hEtail
      have hhigh : 9≤r%10+d := by omega
      have hrs := phase16_high_second r q hr hq hhigh
      have hxs := aligned_nine_or_eighteen x c r hx hc hcarry rfl hrs
      have hsmall : x≤15 := phase14_next_le_fifteen U x X hU hu hmap14
      rcases hxs with ⟨hx14,hc0⟩|⟨hx18,_⟩
      · refine ⟨X,?_,hX,hc0⟩
        rw [hx14]
      · exact False.elim (by omega)

#print axioms phase14_sixteen_head_nine_second
end UniformCapLeftTailDynamics.PhaseFifteenNineSecond
