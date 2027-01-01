import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyThreeNineNineSecond
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical

/-! Actual second-cell carries in the same phase25--31 words.
The complete terminal16, terminal10, and consumed6 equations are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyFourPrefix PhaseTwentyEightPrefix
open N76UniformCapAccounting
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySevenNineNineSecond

abbrev Head31Set (a : Nat) : Prop :=
  a=2 ∨ a=3 ∨ a=4 ∨ a=7 ∨ a=8

abbrev MiddleSupport (u k : Nat) : Prop :=
  u≠3 ∧ u≠4 ∧ (u=5 → k=1) ∧ (u=7 → k=0)

abbrev LatePorts (y g u k : Nat) : Prop :=
  (y=10 → g=0 ∧ u=2) ∧
  (y=11 → g=1 ∧ u=5 ∧ k=1) ∧
  (y=12 → g=1 → u=7 ∧ k=0)

private theorem thirty_scalar
    (v c s q a : Nat) (hc : c≤1) (hq : q≤1)
    (hvc : (v+c)/10=0)
    (hs : s=(v+1)%10+(v+c)%10)
    (ha : a=s%10+(s+q)/10) (hhead : Head31Set a) :
    v≠4 ∧ v≠9 := by
  have hcb : c=0 ∨ c=1 := by omega
  have hqb : q=0 ∨ q=1 := by omega
  constructor
  · intro hv
    subst v
    rcases hcb with rfl|rfl <;> rcases hqb with rfl|rfl <;>
      simp_all [Head31Set]
  · intro hv
    subst v
    rcases hcb with rfl|rfl <;> rcases hqb with rfl|rfl <;>
      simp_all [Head31Set]

/-- The actual reverse inlet1/outlet0 is essential at the head10 tail. -/
theorem phase29_ten_second_not_four_nine
    (A D Z : List Nat) (hA : bounded A) (hD : bounded D)
    (hhead : A.headD 0=10) (htail : exitCarry A.tail.reverse 1=0)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hmap : phase30Prefix D=6::Z) (hZhead : Head31Set (Z.headD 0)) :
    A.tail.headD 0≠4 ∧ A.tail.headD 0≠9 := by
  cases A with
  | nil =>
    change (0:Nat)=10 at hhead
    omega
  | cons a T =>
    have ha : a=10 := by simpa only [List.headD_cons] using hhead
    subst a
    cases T with
    | nil =>
      change (1:Nat)=0 at htail
      omega
    | cons v Y =>
      have hY : bounded Y := by
        intro x hx
        exact hA x (List.mem_cons_of_mem 10 (List.mem_cons_of_mem v hx))
      let c := exitCarry Y.reverse 1
      have hc : c≤1 := exit_bound Y.reverse 1 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
      have hvc : (v+c)/10=0 := by
        simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,c]
          using htail
      let s := (v+1)%10+(v+c)%10
      let R := N152CarrySeparation.NeutralRunInverse.aligned Y ((v+1)/10) 1
      have hwhole : exitCarry (v::Y).reverse 1=0 := htail
      have hDword : D=0::s::R := by
        rw [hDform,aligned_cons,aligned_cons]
        simp only [hwhole,Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,s,R,c]
      have hs18 : s≤18 := hD s (by rw [hDword]; simp)
      have hR : bounded R := by
        intro x hx
        exact hD x (by rw [hDword]; simp [hx])
      let q := exitCarry R.reverse 0
      have hq : q≤1 := exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have hsr : exitCarry (s::R).reverse 0=(s+q)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,q]
      have hsq : (s+q)/10≤1 := by omega
      have hsm : ((s+q)/10)%10=(s+q)/10 := Nat.mod_eq_of_lt (by omega)
      have hhi := ffba_twelve_nine_nine_reverse_digits_cons 0 (s::R) 0
      have hz : Z.headD 0=s%10+(s+q)/10 := by
        have hh := congrArg (fun W : List Nat => W.tail.headD 0) hmap
        rw [hDword] at hh
        have hh' : s%10+(exitCarry (s::R).reverse 0)%10=Z.headD 0 := by
          simpa only [phase30Prefix,hhi,digits,List.cons_append,
            List.zipWith_cons_cons,List.tail_cons,List.headD_cons,Nat.add_zero,
            Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv] using hh
        rw [hsr,hsm] at hh'
        exact hh'.symm
      have hnew := thirty_scalar v c s q (Z.headD 0) hc hq hvc rfl hz hZhead
      simpa only [List.tail_cons,List.headD_cons] using hnew

private theorem twenty_eight_scalar
    (u k e t v : Nat) (hk : k≤1) (he : e≤1)
    (ht : t=2*u+k) (hv : v=t%10+3+(t+e)/10)
    (hv8 : v≤8) (hv4 : v≠4) : MiddleSupport u k := by
  have hkb : k=0 ∨ k=1 := by omega
  have heb : e=0 ∨ e=1 := by omega
  refine ⟨?_,?_,?_,?_⟩
  · intro hu
    subst u
    rcases hkb with rfl|rfl <;> rcases heb with rfl|rfl <;> simp_all
  · intro hu
    subst u
    rcases hkb with rfl|rfl <;> rcases heb with rfl|rfl <;> simp_all
  · intro hu
    subst u
    rcases hkb with rfl|rfl <;> rcases heb with rfl|rfl <;> simp_all
  · intro hu
    subst u
    rcases hkb with rfl|rfl <;> rcases heb with rfl|rfl <;> simp_all

/-- No terminal10 is substituted for the actual phase29 second cell. -/
theorem phase27_one_second_support
    (P W A : List Nat) (hP : bounded P) (hW : bounded W) (hA : bounded A)
    (hhead : P.headD 0=1) (hPtail : exitCarry P.tail.reverse 1=0)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned P 1 1)
    (hmap : phase28Prefix W=A++[10])
    (hAtail : exitCarry A.tail.reverse 1=0)
    (hA4 : A.tail.headD 0≠4) (hA9 : A.tail.headD 0≠9) :
    MiddleSupport (P.tail.headD 0) (exitCarry P.tail.tail.reverse 1) := by
  cases P with
  | nil =>
    change (0:Nat)=1 at hhead
    omega
  | cons p T =>
    have hp : p=1 := by simpa only [List.headD_cons] using hhead
    subst p
    cases T with
    | nil =>
      change (1:Nat)=0 at hPtail
      omega
    | cons u U =>
      have hU : bounded U := by
        intro x hx
        exact hP x (List.mem_cons_of_mem 1 (List.mem_cons_of_mem u hx))
      let k := exitCarry U.reverse 1
      have hk : k≤1 := exit_bound U.reverse 1 (by decide)
        (fun x hx => hU x (List.mem_reverse.mp hx))
      have huk : (u+k)/10=0 := by
        simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,k]
          using hPtail
      have hum : u%10=u := Nat.mod_eq_of_lt (by omega)
      have hukm : (u+k)%10=u+k := Nat.mod_eq_of_lt (by omega)
      have huq : u/10=0 := Nat.div_eq_of_lt (by omega)
      let t := 2*u+k
      let R := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
      have hwhole : exitCarry (u::U).reverse 1=0 := hPtail
      have hWword : W=3::t::R := by
        have hs : u+(u+k)=2*u+k := by omega
        rw [hWform,aligned_cons,aligned_cons]
        simp only [hwhole,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,Nat.add_zero,
          hum,hukm,huq,hs,k,t,R]
      have ht18 : t≤18 := hW t (by rw [hWword]; simp)
      have hR : bounded R := by
        intro x hx
        exact hW x (by rw [hWword]; simp [hx])
      let e := exitCarry R.reverse 1
      have he : e≤1 := exit_bound R.reverse 1 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have htr : exitCarry (t::R).reverse 1=(t+e)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,e]
      have htq : (t+e)/10≤1 := by omega
      have hpad : (3+(t+e)/10)%10=3+(t+e)/10 := Nat.mod_eq_of_lt (by omega)
      cases A with
      | nil =>
        change (1:Nat)=0 at hAtail
        omega
      | cons a A1 =>
        cases A1 with
        | nil =>
          change (1:Nat)=0 at hAtail
          omega
        | cons v V =>
          have hV : bounded V := by
            intro x hx
            exact hA x (List.mem_cons_of_mem a (List.mem_cons_of_mem v hx))
          have hc := exit_bound V.reverse 1 (by decide)
            (fun x hx => hV x (List.mem_reverse.mp hx))
          have hvc : (v+exitCarry V.reverse 1)/10=0 := by
            simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry]
              using hAtail
          have hv8 : v≤8 := by
            change v≠9 at hA9
            omega
          have hhi := ffba_twelve_nine_nine_reverse_digits_cons 3 (t::R) 1
          have hv : v=t%10+3+(t+e)/10 := by
            have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
            rw [hWword] at hh
            have hh' : t%10+(3+exitCarry (t::R).reverse 1)%10=v := by
              simpa only [phase28Prefix,hhi,digits,List.cons_append,
                List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
                Nat.add_zero,Nat.reduceDiv] using hh
            rw [htr,hpad] at hh'
            simpa only [Nat.add_assoc] using hh'.symm
          have hs := twenty_eight_scalar u k e t v hk he rfl hv hv8 hA4
          simpa only [List.tail_cons,List.headD_cons,k] using hs

private theorem twenty_six_scalar
    (y g r e u k : Nat) (hg : g≤1) (he : e≤1)
    (hr : r=y%10+(y+g)%10)
    (hu : u=(r+1)%10+1+(r+e)/10)
    (hmid : MiddleSupport u k) : LatePorts y g u k := by
  have hgb : g=0 ∨ g=1 := by omega
  have heb : e=0 ∨ e=1 := by omega
  refine ⟨?_,?_,?_⟩
  · intro hy
    subst y
    rcases hgb with rfl|rfl <;> rcases heb with rfl|rfl <;>
      simp_all [MiddleSupport]
  · intro hy
    subst y
    rcases hgb with rfl|rfl <;> rcases heb with rfl|rfl <;>
      simp_all [MiddleSupport]
  · intro hy hg1
    subst y
    subst g
    rcases heb with rfl|rfl <;> simp_all [MiddleSupport]

/-- The actual phase25 second-cell carry is transported through the
complete phase26 word; the later restrictions use the same phase27 tail. -/
theorem phase25_five_later_second_ports
    (Z W P : List Nat) (hZ : bounded Z) (hW : bounded W)
    (hhead : Z.headD 0=5) (hZtail : exitCarry Z.tail.reverse 0=1)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned Z 0 0)
    (hmap : phase26Prefix W=P++[16])
    (hPtail : exitCarry P.tail.reverse 1=0)
    (hmid : MiddleSupport (P.tail.headD 0) (exitCarry P.tail.tail.reverse 1)) :
    LatePorts (Z.tail.headD 0) (exitCarry Z.tail.tail.reverse 0)
      (P.tail.headD 0) (exitCarry P.tail.tail.reverse 1) := by
  cases Z with
  | nil =>
    change (0:Nat)=5 at hhead
    omega
  | cons z T =>
    have hz : z=5 := by simpa only [List.headD_cons] using hhead
    subst z
    cases T with
    | nil =>
      change (0:Nat)=1 at hZtail
      omega
    | cons y Y =>
      have hY : bounded Y := by
        intro x hx
        exact hZ x (List.mem_cons_of_mem 5 (List.mem_cons_of_mem y hx))
      let g := exitCarry Y.reverse 0
      have hg : g≤1 := exit_bound Y.reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
      let r := y%10+(y+g)%10
      let R := N152CarrySeparation.NeutralRunInverse.aligned Y (y/10) 0
      have hwhole : exitCarry (y::Y).reverse 0=1 := hZtail
      have hWword : W=11::r::R := by
        rw [hWform,aligned_cons,aligned_cons]
        simp only [hwhole,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,r,R,g]
      have hr18 : r≤18 := hW r (by rw [hWword]; simp)
      have hR : bounded R := by
        intro x hx
        exact hW x (by rw [hWword]; simp [hx])
      let e := exitCarry R.reverse 0
      have he : e≤1 := exit_bound R.reverse 0 (by decide)
        (fun x hx => hR x (List.mem_reverse.mp hx))
      have hrr : exitCarry (r::R).reverse 0=(r+e)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,e]
      have hrq : (r+e)/10≤1 := by omega
      have hpad : (11+(r+e)/10)%10=1+(r+e)/10 := by omega
      cases P with
      | nil =>
        change (1:Nat)=0 at hPtail
        omega
      | cons p P1 =>
        cases P1 with
        | nil =>
          change (1:Nat)=0 at hPtail
          omega
        | cons u U =>
          have hhi := ffba_twelve_nine_nine_reverse_digits_cons 11 (r::R) 0
          have hu : u=(r+1)%10+1+(r+e)/10 := by
            have hh := congrArg (fun L : List Nat => L.tail.headD 0) hmap
            rw [hWword] at hh
            have hh' : (r+1)%10+(11+exitCarry (r::R).reverse 0)%10=u := by
              simpa only [phase26Prefix,hhi,digits,List.cons_append,
                List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
                Nat.add_zero,Nat.reduceDiv] using hh
            rw [hrr,hpad] at hh'
            simpa only [Nat.add_assoc] using hh'.symm
          have hs := twenty_six_scalar y g r e u (exitCarry U.reverse 1)
            hg he rfl hu hmid
          simpa only [List.tail_cons,List.headD_cons,g] using hs

/-- Reuse the accepted head-set extraction without reproving it. -/
macro "nine_nine_late_head31_support" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineNineExclusion
    `UniformCapLeftTailDynamics.phase31_head_support))

theorem same_trace_late_second_ports
    (Q : Nat → List Nat)
    (h23 : PhaseTwentyThreeTwentySevenTrace Q (Q 23))
    (h27 : PhaseTwentySevenThirtyOneTrace Q (Q 27))
    (h25head : (Q 25).headD 0=5)
    (h25tail : exitCarry (Q 25).tail.reverse 0=1)
    (h27head : (Q 27).headD 0=1)
    (h27tail : exitCarry (Q 27).tail.reverse 1=0)
    (h29head : (Q 29).headD 0=10)
    (h31state : PhaseThirtyOneHeadState ((Q 31).headD 0)
      (exitCarry (Q 31).tail.reverse 0) ((Q 33).headD 0)) :
    (Q 29).tail.headD 0≠4 ∧ (Q 29).tail.headD 0≠9 ∧
      MiddleSupport ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1) ∧
      LatePorts ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0)
        ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1) := by
  have ht23 := h23
  rcases ht23 with ⟨_,_,_,_,_,_,_,_,hZ,_,_,hWform,hW,_,hm26,_⟩
  have ht27 := h27
  rcases ht27 with ⟨hP,_,_,_,h28form,h28,hm28,hA,h30form,_,_,hD,hm30,_,hcases⟩
  have h29tail : exitCarry (Q 29).tail.reverse 1=0 := by
    rcases hcases with ⟨h9,_,_⟩|⟨_,hzero⟩|⟨h14,_,_⟩
    · have hh : (10:Nat)=9 := h29head.symm.trans h9
      omega
    · exact hzero
    · have hh : (10:Nat)=14 := h29head.symm.trans h14
      omega
  have h31head : Head31Set ((Q 31).headD 0) :=
    nine_nine_late_head31_support _ _ _ h31state
  have h29new := phase29_ten_second_not_four_nine (Q 29) (Q 30) (Q 31)
    hA hD h29head h29tail h30form hm30 h31head
  have hmiddle := phase27_one_second_support (Q 27) (Q 28) (Q 29)
    hP h28 hA h27head h27tail h28form hm28 h29tail h29new.1 h29new.2
  have hlate := phase25_five_later_second_ports (Q 25) (Q 26) (Q 27)
    hZ hW h25head h25tail hWform hm26 h27tail hmiddle
  exact ⟨h29new.1,h29new.2,hmiddle,hlate⟩

private theorem six_row_later_heads (a c z f p g : Nat)
    (ha : a=6)
    (hrows : (a,c,z,f,p,g)∈
      ([(6,0,5,1,1,0),(7,0,7,1,5,1)] :
        List (Nat × Nat × Nat × Nat × Nat × Nat))) :
    z=5 ∧ p=1 ∧ g=0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hrows
  rcases hrows with ⟨_,_,hz,_,hp,hg⟩|⟨ha7,_,_,_,_,_⟩
  · exact ⟨hz,hp,hg⟩
  · omega

/-- The original B is preserved. The accepted auxiliary B0 supplies
only same-Q later traces; it is never substituted for the original B. -/
theorem returning_nine_nine_late_second_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2]) (V B : List Nat)
    (htrace : PhaseFifteenNineteenHeadTrace Q V B)
    (hlater : PhaseFifteenTwelveOneSecondTrace Q B)
    (h12 : B.headD 0=12) (h9 : B.tail.headD 0=9)
    (h99 : B.tail.tail.headD 0=9)
    (hport : exitCarry B.tail.tail.tail.reverse 1=1) :
    PhaseFifteenNineteenHeadTrace Q V B ∧
      PhaseFifteenTwelveOneSecondTrace Q B ∧
      PhaseTwentyThreeTwentySevenTrace Q (Q 23) ∧
      PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseTwentyThreeNineNineSecond.SecondSupport
        ((Q 23).tail.headD 0) (exitCarry (Q 23).tail.tail.reverse 1)
        ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0) ∧
      (Q 29).tail.headD 0≠4 ∧ (Q 29).tail.headD 0≠9 ∧
      MiddleSupport ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1) ∧
      LatePorts ((Q 25).tail.headD 0) (exitCarry (Q 25).tail.tail.reverse 0)
        ((Q 27).tail.headD 0) (exitCarry (Q 27).tail.tail.reverse 1) := by
  have hb := PhaseFifteenTwelveNineNineLater.returning_twelve_nine_nine_later
    Q V B htrace hlater h12 h9 h99 hport
  have h23head : (Q 23).headD 0=6 := hb.2.2.2.2.2.2.2.2.2
  obtain ⟨B0,_,_,_,_,_,_,_,_,h23,h27,_,_,_,_,_,hs31,h29ten,_,h25tail,htwo⟩ :=
    returning_phase12_two_phase29_ten_trace Q h P hrow12
  have hheads := six_row_later_heads _ _ _ _ _ _ h23head htwo
  have hs23 := PhaseTwentyThreeNineNineSecond.returning_nine_nine_second_support
    Q V B htrace hlater h12 h9 h99 hport h23 h25tail
  have hs := same_trace_late_second_ports Q h23 h27 hheads.1 h25tail
    hheads.2.1 hheads.2.2 h29ten hs31
  exact ⟨htrace,hlater,h23,h27,hs23.2.2.2,hs⟩

end PhaseTwentySevenNineNineSecond
#print axioms PhaseTwentySevenNineNineSecond.phase29_ten_second_not_four_nine
#print axioms PhaseTwentySevenNineNineSecond.phase27_one_second_support
#print axioms PhaseTwentySevenNineNineSecond.phase25_five_later_second_ports
#print axioms PhaseTwentySevenNineNineSecond.same_trace_late_second_ports
#print axioms PhaseTwentySevenNineNineSecond.returning_nine_nine_late_second_ports
end UniformCapLeftTailDynamics
