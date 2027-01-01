import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseTwentyNineSecondTwo
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelvePreimage

/-! Earlier complete-word preimages for the surviving phase33 head12 branch.
The physical statement retains the actual phase12 terminal2 hypothesis. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseTwentyEightPrefix PhaseThirtyThreeTwelvePreimage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTwelveEarlierSources

def phase30AfterSecond (L : List Nat) (u : Nat) : List Nat :=
  List.zipWith (·+·) (digits L (u/10)++[2+exitCarry L (u/10)])
    (((u+exitCarry L.reverse 0)%10)::(digits L.reverse 0).reverse)

abbrev EarlierRows (s v c u : Nat) : Prop :=
  (v=1+2*s ∧ c=1 ∧ u=4+4*s) ∨
  (v=6+2*s ∧ c=0 ∧ u=13+4*s)

private theorem earlier_scalar
    (s v c u q : Nat) (hs : s≤1) (hc : c≤1) (hq : q≤1)
    (hvc : (v+c)/10=0)
    (hu : u=(v+1)%10+(v+c)%10)
    (ha : 4+4*s=u%10+(u+q)/10) : EarlierRows s v c u := by
  have _ := hs
  have hv9 : v≤9 := by omega
  have hvne9 : v≠9 := by
    intro hv
    have hc0 : c=0 := by omega
    have hu9 : u=9 := by
      simpa only [hv,hc0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod] using hu
    omega
  have hv8 : v≤8 := by omega
  have hm1 : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (v+c)%10=v+c := Nat.mod_eq_of_lt (by omega)
  have hulin : u=2*v+1+c := by rw [hm1,hm2] at hu; omega
  have hu18 : u≤18 := by omega
  have hpre : u=4+4*s ∨ u=13+4*s := by
    by_cases hult : u<10
    · have hum : u%10=u := Nat.mod_eq_of_lt hult
      have hu8 : u≤8 := by rw [hum] at ha; omega
      have huq : (u+q)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl (by rw [hum,huq] at ha; omega)
    · have hu10 : 10≤u := by omega
      have hum : u%10=u-10 := by omega
      have huq : (u+q)/10=1 := by omega
      exact Or.inr (by rw [hum,huq] at ha; omega)
  rcases hpre with hlo|hhi
  · have hc1 : c=1 := by omega
    exact Or.inl ⟨by omega,hc1,hlo⟩
  · have hc0 : c=0 := by omega
    exact Or.inr ⟨by omega,hc0,hhi⟩

abbrev EarlierWords (A D Z : List Nat) (s : Nat) : Prop :=
  ∃ v Y u L,
    A=10::v::Y ∧ bounded Y ∧
    D=0::u::L ∧ bounded L ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1 ∧
    Z=(4+4*s)::phase30AfterSecond L u ∧
    EarlierRows s v (exitCarry Y.reverse 1) u ∧
    L.length=Y.length

/-- The complete consumed6 equation determines the earlier second cell.
The output suffix includes the actual terminal2 carry contribution.
No nonempty hypothesis is imposed on the remaining Y suffix. -/
theorem phase29_ten_phase31_four_eight_sources
    (A D Z : List Nat) (s : Nat) (hs : s≤1)
    (hA : bounded A) (hD : bounded D)
    (hhead : A.headD 0=10) (htail : exitCarry A.tail.reverse 1=0)
    (hDform : D=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (hmap : phase30Prefix D=6::Z)
    (hZhead : Z.headD 0=4+4*s) : EarlierWords A D Z s := by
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
      have hwhole : exitCarry (v::Y).reverse 1=0 := by
        simpa only [List.tail_cons] using htail
      have hvc : (v+c)/10=0 := by
        simpa only [List.reverse_cons,exit_append,exitCarry,c] using hwhole
      let u := (v+1)%10+(v+c)%10
      let M := N152CarrySeparation.NeutralRunInverse.aligned Y ((v+1)/10) 1
      have hDword : D=0::u::M := by
        rw [hDform,aligned_cons,aligned_cons]
        simp only [hwhole,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,
          Nat.reduceDiv,u,c,M]
      have hu18 : u≤18 := by
        apply hD u
        rw [hDword]
        exact List.mem_cons_of_mem 0 List.mem_cons_self
      have hM : bounded M := by
        intro x hx
        apply hD x
        rw [hDword]
        exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem u hx)
      let q := exitCarry M.reverse 0
      have hq : q≤1 := exit_bound M.reverse 0 (by decide)
        (fun x hx => hM x (List.mem_reverse.mp hx))
      have hqr : exitCarry (u::M).reverse 0=(u+q)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,q]
      have hrm : ((u+q)/10)%10=(u+q)/10 :=
        Nat.mod_eq_of_lt (by omega)
      have hDreverse : exitCarry (0::u::M).reverse 0=0 := by
        rw [List.reverse_cons,exit_append]
        change (0+exitCarry (u::M).reverse 0)/10=0
        rw [hqr]
        exact Nat.div_eq_of_lt (by omega)
      have hhi0 := ffba_twelve_nine_nine_reverse_digits_cons 0 (u::M) 0
      have hhiu := ffba_twelve_nine_nine_reverse_digits_cons u M 0
      rw [hhiu,hqr] at hhi0
      have hraw : phase30Prefix (0::u::M)=
          6::(u%10+(u+q)/10)::phase30AfterSecond M u := by
        simp only [phase30Prefix,hDreverse,hhi0,digits,exitCarry,
          Nat.add_zero,Nat.zero_add,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,hrm,List.cons_append,List.zipWith_cons_cons,
          phase30AfterSecond,q]
      have hcut : (u%10+(u+q)/10)::phase30AfterSecond M u=Z := by
        have hm := hmap
        rw [hDword,hraw] at hm
        exact (List.cons.inj hm).2
      have hout : 4+4*s=u%10+(u+q)/10 := by
        have hh := congrArg (fun X : List Nat => X.headD 0) hcut
        simp only [List.headD_cons] at hh
        exact (hh.trans hZhead).symm
      have hrows : EarlierRows s v c u :=
        earlier_scalar s v c u q hs hc hq hvc rfl hout
      have hv8 : v≤8 := by
        rcases hrows with ⟨hv,_,_⟩|⟨hv,_,_⟩ <;> omega
      have hvdiv : (v+1)/10=0 := Nat.div_eq_of_lt (by omega)
      have hMword : M=N152CarrySeparation.NeutralRunInverse.aligned Y 0 1 := by
        change N152CarrySeparation.NeutralRunInverse.aligned Y ((v+1)/10) 1=_
        rw [hvdiv]
      have hZword : Z=(4+4*s)::phase30AfterSecond M u := by
        simpa only [←hout] using hcut.symm
      have hlen : M.length=Y.length := by
        rw [hMword]
        simp [N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
      exact ⟨v,Y,u,M,rfl,hY,hDword,hM,hMword,hZword,hrows,hlen⟩

/-- The phase12 terminal2 cut is retained explicitly. Both complete
phase27--31 and phase31--38 traces and the head12 preimage remain. -/
theorem returning_phase12_two_head12_earlier_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h12 : (Q 33).headD 0=12) :
    PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧
      PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelvePreimageTrace Q ∧
      ∃ s, s≤1 ∧ (Q 31).headD 0=4+4*s ∧
        exitCarry (Q 31).tail.reverse 0=s ∧
        EarlierWords (Q 29) (Q 30) (Q 31) s := by
  obtain ⟨h27,hheads,h29,h29tail,h30,hm30,_⟩ :=
    returning_phase12_two_phase29_second_ne_two Q h P hrow12
  obtain ⟨h31,hpre⟩ := returning_phase33_twelve_preimage Q h h12
  have htwo :
      ((Q 31).headD 0=4 ∧ exitCarry (Q 31).tail.reverse 0=0) ∨
      ((Q 31).headD 0=8 ∧ exitCarry (Q 31).tail.reverse 0=1) := by
    rw [h12] at hheads
    simpa [PhaseThirtyOneHeadState] using hheads
  have hkeep := h27
  obtain ⟨_,_,_,_,_,_,_,hA,_,_,_,hD,_⟩ := h27
  refine ⟨hkeep,h31,hpre,?_⟩
  rcases htwo with ⟨h4,hc0⟩|⟨h8,hc1⟩
  · have hhead : (Q 31).headD 0=4+4*0 := by
      simpa only [Nat.mul_zero,Nat.add_zero] using h4
    exact ⟨0,by decide,hhead,hc0,
      phase29_ten_phase31_four_eight_sources (Q 29) (Q 30) (Q 31) 0
        (by decide) hA hD h29 h29tail h30 hm30 hhead⟩
  · have hhead : (Q 31).headD 0=4+4*1 := by
      simpa only [Nat.mul_one,Nat.reduceAdd] using h8
    exact ⟨1,by decide,hhead,hc1,
      phase29_ten_phase31_four_eight_sources (Q 29) (Q 30) (Q 31) 1
        (by decide) hA hD h29 h29tail h30 hm30 hhead⟩

#print axioms phase29_ten_phase31_four_eight_sources
#print axioms returning_phase12_two_head12_earlier_sources
end PhaseThirtyThreeTwelveEarlierSources
end UniformCapLeftTailDynamics
