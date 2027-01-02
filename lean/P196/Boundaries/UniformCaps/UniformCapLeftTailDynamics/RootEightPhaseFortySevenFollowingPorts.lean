import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion

/-! Actual phase48 terminal4 and phase46 inner-word ports. The complete
coupled trace and the same U from Q45=8::U are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortySixFiftyComplete PhaseFortySixInnerWord
open PhaseThirtyThreeTwelveCoupledTrace PhaseFiftyHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortySevenFollowingPorts

private theorem terminal_four_head_upper
    (Z : List Nat) (hZr : exitCarry Z.reverse 0=0)
    (hZ9 : Z.headD 0≠9) :
    (Z++[4]).headD 0≤8 := by
  cases Z with
  | nil => decide
  | cons z B =>
    have hq : (z+exitCarry B.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hZr
    have hz9 : z≠9 := by simpa only [List.headD_cons] using hZ9
    change z≤8
    omega

private theorem phase48_source_port_scalar
    (a c d q z : Nat) (hc : c≤1)
    (hd : d=(a+1)%10+(a+c)%10)
    (he : z=(d+1)%10+1+(d+q)/10)
    (hz : z≤8) :
    a≠13 ∧ a≠18 ∧ (a=17 → c=0) := by
  have hc01 : c=0 ∨ c=1 := by omega
  refine ⟨?_,?_,?_⟩
  · intro ha
    subst a
    rcases hc01 with rfl | rfl
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceMod] at hd
      subst d
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
  · intro ha
    subst a
    rcases hc01 with rfl | rfl
    all_goals
      simp only [Nat.reduceAdd,Nat.reduceMod] at hd
      subst d
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
  · intro ha
    subst a
    by_cases hc0 : c=0
    · exact hc0
    · have hc1 : c=1 := by omega
      subst c
      simp only [Nat.reduceAdd,Nat.reduceMod] at hd
      subst d
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega

/-- The target may be empty: its appended terminal4 still has head at
most8. The following source port is the actual reverse inlet1 outlet. -/
theorem phase48_thirteen_eighteen_seventeen_ports
    (A D Z : List Nat) (hA : bounded A)
    (hword : D=N152CarrySeparation.NeutralRunInverse.aligned A 1 1)
    (hZr : exitCarry Z.reverse 0=0) (hZ9 : Z.headD 0≠9)
    (hmap : phase48Prefix D=Z++[4]) :
    A.headD 0≠13 ∧ A.headD 0≠18 ∧
      (A.headD 0=17 → exitCarry A.tail.reverse 1=0) := by
  have hz := terminal_four_head_upper Z hZr hZ9
  cases A with
  | nil => decide
  | cons a A =>
    have htail : bounded A := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    let c := exitCarry A.reverse 1
    let d := (a+1)%10+(a+c)%10
    let G := N152CarrySeparation.NeutralRunInverse.aligned A ((a+1)/10) 1
    have hc : c≤1 := exit_bound A.reverse 1 (by decide)
      (by simpa [bounded] using htail)
    have hDc : D=d::G := by
      simpa only [d,G,c] using hword.trans (aligned_cons a A 1 1)
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have he0 : (d+1)%10+(1+(d+exitCarry G.reverse 0)/10)=
        (Z++[4]).headD 0 := by
      simpa only [hDc,phase48Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry] using hh
    have he : (Z++[4]).headD 0=(d+1)%10+1+(d+exitCarry G.reverse 0)/10 := by
      omega
    have hs := phase48_source_port_scalar a c d
      (exitCarry G.reverse 0) ((Z++[4]).headD 0) hc rfl he hz
    simpa only [List.headD_cons,List.tail_cons,c] using hs

private theorem phase46_inner_port_scalar
    (u c r a : Nat) (hc : c≤1) (hr : r≤1)
    (ha : a=(2*u+c+1)%10+6+(2*u+c+r)/10)
    (halow : 9≤a) (ha13 : a≠13) :
    u≠0 ∧ (u=3 → c=1) ∧ (u=4 → c=0) ∧
      (u=5 → c=1) ∧ (u=7 → c=0) := by
  have hc01 : c=0 ∨ c=1 := by omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hu
    subst u
    rcases hc01 with rfl | rfl
    all_goals
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at ha
      omega
  · intro hu
    subst u
    by_cases hc1 : c=1
    · exact hc1
    · have hc0 : c=0 := by omega
      subst c
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at ha
      have hbad : a=13 := by omega
      exact False.elim (ha13 hbad)
  · intro hu
    subst u
    by_cases hc0 : c=0
    · exact hc0
    · have hc1 : c=1 := by omega
      subst c
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at ha
      omega
  · intro hu
    subst u
    by_cases hc1 : c=1
    · exact hc1
    · have hc0 : c=0 := by omega
      subst c
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at ha
      omega
  · intro hu
    subst u
    by_cases hc0 : c=0
    · exact hc0
    · have hc1 : c=1 := by omega
      subst c
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod] at ha
      have hbad : a=13 := by omega
      exact False.elim (ha13 hbad)

/-- Both complete words V and A remain explicit. Nonemptiness of U is
the established actual Q45-tail premise; no new suffix nonemptiness is
introduced. Every following port uses the true reverse inlet1. -/
theorem phase46_inner_source_following_ports
    (U V A : List Nat)
    (hU : bounded U) (hUne : U≠[])
    (hUr : exitCarry U.reverse 1=0)
    (hV : bounded V) (hA : bounded A)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned U 0 1)
    (hAword : A=phase46Prefix V)
    (hAr : exitCarry A.reverse 1=1) (hA13 : A.headD 0≠13) :
    U.headD 0≠0 ∧
      (U.headD 0=3 → exitCarry U.tail.reverse 1=1) ∧
      (U.headD 0=4 → exitCarry U.tail.reverse 1=0) ∧
      (U.headD 0=5 → exitCarry U.tail.reverse 1=1) ∧
      (U.headD 0=7 → exitCarry U.tail.reverse 1=0) := by
  cases U with
  | nil => exact False.elim (hUne rfl)
  | cons u U =>
    have htail : bounded U := by
      intro x hx
      exact hU x (List.mem_cons_of_mem u hx)
    let c := exitCarry U.reverse 1
    have hc : c≤1 := exit_bound U.reverse 1 (by decide)
      (by simpa [bounded] using htail)
    have hq : (u+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hUr
    have hlow : u+c<10 := by omega
    have hu : u<10 := by omega
    have hmu : u%10=u := Nat.mod_eq_of_lt hu
    have hmuc : (u+c)%10=u+c := Nat.mod_eq_of_lt hlow
    have hud : u/10=0 := Nat.div_eq_of_lt hu
    let G := N152CarrySeparation.NeutralRunInverse.aligned U 0 1
    have hVc : V=(2*u+c)::G := by
      have hh := hVword.trans (aligned_cons u U 0 1)
      change V=((u+0)%10+(u+c)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned U ((u+0)/10) 1 at hh
      simpa only [G,Nat.add_zero,hmu,hmuc,hud,Nat.two_mul,Nat.add_assoc] using hh
    have hG : bounded G := by
      intro x hx
      have hxV : x∈V := by
        rw [hVc]
        exact List.mem_cons_of_mem _ hx
      exact hV x hxV
    let r := exitCarry G.reverse 1
    have hr : r≤1 := exit_bound G.reverse 1 (by decide)
      (by simpa [bounded] using hG)
    have hh := congrArg (fun X : List Nat => X.headD 0) hAword
    have he0 : A.headD 0=(2*u+c+1)%10+
        (6+(2*u+c+r)/10) := by
      simpa only [hVc,phase46Prefix,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,r] using hh
    have he : A.headD 0=(2*u+c+1)%10+6+(2*u+c+r)/10 := by omega
    have halow : 9≤A.headD 0 := by
      cases A with
      | nil =>
        change (0:Nat)=(2*u+c+1)%10+6+(2*u+c+r)/10 at he
        omega
      | cons a B =>
        have hB : bounded B := by
          intro x hx
          exact hA x (List.mem_cons_of_mem a hx)
        have hb : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
          (by simpa [bounded] using hB)
        have haq : (a+exitCarry B.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
        change 9≤a
        omega
    have hs := phase46_inner_port_scalar u c r (A.headD 0) hc hr he halow hA13
    simpa only [List.headD_cons,List.tail_cons,c] using hs

abbrev FortySevenPortTrace (Q : Nat → List Nat) : Prop :=
  (Q 47).headD 0≠13 ∧ (Q 47).headD 0≠18 ∧
    ((Q 47).headD 0=17 → exitCarry (Q 47).tail.reverse 1=0) ∧
    ∃ U : List Nat,
      Q 45=8::U ∧ bounded U ∧ U≠[] ∧
      exitCarry U.reverse 1=0 ∧ exitCarry U 0=1 ∧
      Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14] ∧
      Q 47=phase46Prefix (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) ∧
      U.headD 0≠0 ∧
      (U.headD 0=3 → exitCarry U.tail.reverse 1=1) ∧
      (U.headD 0=4 → exitCarry U.tail.reverse 1=0) ∧
      (U.headD 0=5 → exitCarry U.tail.reverse 1=1) ∧
      (U.headD 0=7 → exitCarry U.tail.reverse 1=0)

/-- The whole prior coupled trace and phase50 guard remain intact.
The U here is the actual existing Q45 tail, selected once from its
complete phase46 inner-word supplier. -/
theorem returning_phase47_following_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :
    Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q := by
  have hprior := returning_phase50_head_exclusions Q h
  have hkeep := hprior.1
  have h50keep := hprior.2
  have htrace := hkeep.2.2.2.2.2.1
  have hinner := hkeep.2.2.2.2.2.2.1
  obtain ⟨hEdges,U0,h45word,hU0,hU0ne,hU0r,h45r,h46word,
    h46,h47,h48,h49,h50,h46map,h47f,h47r,h48word,h48map,
    h49f,h49r,h50word,h50map⟩ := htrace
  have h47ports := phase48_thirteen_eighteen_seventeen_ports
    (Q 47) (Q 48) (Q 49) h47 h48word h49r h50keep.2.2.2.2.1 h48map
  obtain ⟨U,h45,hU,hUne,hUr,hUf,h46exact,h47exact⟩ := hinner
  have hV : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) := by
    intro x hx
    have hx46 : x∈Q 46 := by
      rw [h46exact]
      exact List.mem_append_left _ hx
    exact h46 x hx46
  have hUports := phase46_inner_source_following_ports
    U (N152CarrySeparation.NeutralRunInverse.aligned U 0 1) (Q 47)
    hU hUne hUr hV h47 rfl h47exact h47r h47ports.1
  have hnew : FortySevenPortTrace Q :=
    ⟨h47ports.1,h47ports.2.1,h47ports.2.2,U,
      h45,hU,hUne,hUr,hUf,h46exact,h47exact,
      hUports.1,hUports.2.1,hUports.2.2.1,hUports.2.2.2.1,hUports.2.2.2.2⟩
  exact ⟨hkeep,h50keep,hnew⟩

#print axioms phase48_thirteen_eighteen_seventeen_ports
#print axioms phase46_inner_source_following_ports
#print axioms returning_phase47_following_ports
end PhaseFortySevenFollowingPorts
end UniformCapLeftTailDynamics
