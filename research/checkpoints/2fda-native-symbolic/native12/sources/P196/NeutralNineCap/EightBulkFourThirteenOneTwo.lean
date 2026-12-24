import P196.NeutralNineCap.EightBulkPhaseFiveOneTwo
import P196.NeutralNineCap.EightBulkFourThirteenPredecessors

/-! Remove the phase5 [1,2] alternative from the e=0 fourth-prefix
corridor. The preceding actual phase4 double10 suffix bounds the next
coefficient by10, whereas the actual source-seven continuation forces
that same coefficient to12 or16. The original returned family and its
complete physical opening windows are retained throughout. -/
namespace NeutralNineCap.EightBulkFourThirteenOneTwo

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkPhaseFiveOneTwo
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem even_four_long (x v c : Nat)
    (hx : x≤18) (hv : v≤18) (hc : c≤1) :
    evenTail [x,v,10,10] c 0 4=
      [(v+(x+c)/10)%10+(x+(v+1)/10)%10,
       (v+(x+c)/10)/10+(v+1)%10,2,5] := by
  have hq : (x+c)/10≤1 := by omega
  have hq' : (v+(x+c)/10)/10≤1 := by omega
  have hm : (10+(v+(x+c)/10)/10)%10=(v+(x+c)/10)/10 := by omega
  have hd : (10+(v+(x+c)/10)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem before_one_le_ten (x v e : Nat) (hv : v≤18) (he : e≤1)
    (hz : (v+e)/10+(v+1)%10=1) :
    (v+e)%10+(x+(v+1)/10)%10≤10 := by
  have hxm : (x+(v+1)/10)%10≤9 := by
    have hm := Nat.mod_lt (x+(v+1)/10) (by decide : 0<10)
    omega
  by_cases hv9 : v=9
  · have hq : (9+e)/10=1 := by
      simpa only [hv9,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hz
    have he1 : e=1 := by omega
    have hm : (v+e)%10=0 := by rw [hv9,he1] <;> rfl
    omega
  · by_cases hvl : v<9
    · have hm : (v+1)%10=v+1 := Nat.mod_eq_of_lt (by omega)
      have hd : (v+e)/10=0 := Nat.div_eq_of_lt (by omega)
      have hv0 : v=0 := by omega
      have hm' : (v+e)%10=e := by
        simpa only [hv0,Nat.zero_add] using
          (Nat.mod_eq_of_lt (show e<10 by omega))
      omega
    · have hd : (v+e)/10=1 := by omega
      have hm : (v+1)%10=v-9 := by omega
      omega

/-- The actual phase4 double10 boundary excludes a later phase5 [1,2]
with incoming prefix carry1. This uses the same positive whole-clock
return, without replacing any source row or changing the clock. -/
theorem returning_phase5_one_two_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q4 Q5 : List Nat)
    (hroot4 : word 4++R 4=Q4++[10,10])
    (hroot5 : word 5++R 5=Q5++[1,2])
    (hcarry5 : exitCarry Q5 0=1) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have e5 := existingCorridorMiddleEdge k R hk h 5 (by decide)
  have e6 := existingCorridorMiddleEdge k R hk h 6 (by decide)
  have e7 := existingCorridorMiddleEdge k R hk h 7 (by decide)
  have e8 := existingCorridorMiddleEdge k R hk h 8 (by decide)
  have e9 := existingCorridorMiddleEdge k R hk h 9 (by decide)
  have e10 := existingCorridorMiddleEdge k R hk h 10 (by decide)
  have e11 := existingCorridorMiddleEdge k R hk h 11 (by decide)
  have e12 := existingCorridorMiddleEdge k R hk h 12 (by decide)
  obtain ⟨P5,d,_,_,_,_,_,_,hs5,hdopts,_⟩ :=
    phase5_one_two_corridor 0 (R 5) (R 6) (R 7) (R 8) (R 9)
      (R 10) (R 11) (R 12) (R 13) Q5 hroot5 hcarry5
      e5 e6 e7 e8 e9 e10 e11 e12
  have hd12 : 12≤d := by rcases hdopts with hd|hd <;> omega
  change X 4=Q4++[10,10] at hroot4
  change X 5=P5++[d,1,2] at hs5
  have hlen4 : 8≤(X 4).length := by
    change 8≤(wordAt 0 4++R 4).length
    simp only [List.length_append,wordAt_length]
    omega
  rcases List.eq_nil_or_concat Q4 with hz|⟨Q,v,hQ⟩
  · have hl := congrArg List.length hroot4
    simp only [hz,List.length_append,List.length_cons,List.length_nil] at hl
    omega
  · rw [List.concat_eq_append] at hQ
    have hs4v : X 4=Q++[v,10,10] := by
      simpa only [hQ,List.append_assoc,List.singleton_append] using hroot4
    rcases List.eq_nil_or_concat Q with hz|⟨P,x,hP⟩
    · have hl := congrArg List.length hs4v
      simp only [hz,List.length_append,List.length_cons,List.length_nil] at hl
      omega
    · rw [List.concat_eq_append] at hP
      have hs4 : X 4=P++[x,v,10,10] := by
        simpa only [hP,List.append_assoc,List.singleton_append] using hs4v
      have hx : x≤18 := hW.source_bounded 4 (by decide) x (by rw [hs4]; simp)
      have hv : v≤18 := hW.source_bounded 4 (by decide) v (by rw [hs4]; simp)
      let c := exitCarry P (C 4)
      have hc : c≤1 := exit_bound P (C 4) (hW.low_binary 4 (by decide)) (by
        intro y hy
        apply hW.source_bounded 4 (by decide) y
        rw [hs4]
        exact List.mem_append_left [x,v,10,10] hy)
      let u := (v+(x+c)/10)%10+(x+(v+1)/10)%10
      let z := (v+(x+c)/10)/10+(v+1)%10
      have hw4 := hW.window4
      rw [hs4] at hw4
      obtain ⟨U,hU⟩ := even_window_split P [v,10,10] x (C 4) 0 4 9
      have hX5 : X 5=U++[u,z,2] := by
        have heq := hU.symm.trans hw4
        change U++evenTail [x,v,10,10] c 0 4=X 5++[5] at heq
        rw [even_four_long x v c hx hv hc] at heq
        have hh : (U++[u,z,2])++[5]=X 5++[5] := by
          simpa only [u,z,List.append_assoc,List.cons_append,List.nil_append] using heq
        exact (List.append_cancel_right hh).symm
      have hz1 : z=1 := by
        have hcat : (U++[u,z])++[2]=(P5++[d,1])++[2] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hX5.symm.trans hs5
        have hcat' : (U++[u])++[z]=(P5++[d])++[1] := by
          simpa only [List.append_assoc,List.singleton_append] using
            (List.append_cancel_right hcat)
        have hh' := congrArg (fun L : List Nat => L.getLastD 0) hcat'
        simpa only [List.getLastD_concat] using hh'
      have hud : u=d := by
        have hcat : (U++[u])++[1,2]=(P5++[d])++[1,2] := by
          simpa only [hz1,List.append_assoc,List.singleton_append] using hX5.symm.trans hs5
        have hh := congrArg (fun L : List Nat => L.getLastD 0)
          (List.append_cancel_right hcat)
        simpa only [List.getLastD_concat] using hh
      have hq : (x+c)/10≤1 := by omega
      have hu10 : u≤10 := before_one_le_ten x v ((x+c)/10) hv hq hz1
      omega

/-- The fourth-prefix e=0 route now has three phase5 alternatives.
The eliminated option used the same actual prefix carry as its physical
predecessor, rather than an independent binary carry. -/
theorem returning_full_four_thirteen_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : word 0++R 0=P++[a,4+9*j,1,1,4]) :
    (a≤3 ∨ (10≤a ∧ a≤12) ∨ (j=1 ∧ a=9)) ∧
    ∃ P5 w, word 5++R 5=P5++[w,2] ∧
      ((w=0 ∧ exitCarry P5 0=1) ∨
       (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0)) ∧
      ∃ P7 g, word 7++R 7=P7++[g] ∧
        exitCarry P7 (lowInAt 0 7)=0 ∧ (g=5 ∨ g=7) := by
  obtain ⟨ha,P5,w,hs5,hopts,P7,g,hs7,hc7,hg⟩ :=
    EightBulkFourThirteenPredecessors.returning_full_four_thirteen_predecessors
      k R hk h P a j hj hroot
  have hs0 : word 0++R 0=(P++[a])++[4+9*j,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hd : 4+9*j=4+0 ∨ 4+9*j=13+0 := by omega
  have hr := EightBulkFourThirteenCorridor.returning_full_remaining_fourth_corridor
    k R hk h (P++[a]) (4+9*j) 0 (by decide) hd hs0
  obtain ⟨_,_,_,Q4,_,_,_,_,_,h4,_,_,_,_,_⟩ := hr.route
  change word 4++R 4=Q4++[10,10] at h4
  have hopts' :
      (w=0 ∧ exitCarry P5 0=1) ∨
      (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0) := by
    rcases hopts with h0|h1|h5|h6
    · exact Or.inl h0
    · have hs5' : word 5++R 5=P5++[1,2] := by simpa only [h1.1] using hs5
      exact False.elim (returning_phase5_one_two_impossible k R hk h Q4 P5 h4 hs5' h1.2)
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr h6)
  exact ⟨ha,P5,w,hs5,hopts',P7,g,hs7,hc7,hg⟩

theorem returning_cap_four_thirteen_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : R 0=P++[a,4+9*j,1,1,4]) :
    (a≤3 ∨ (10≤a ∧ a≤12) ∨ (j=1 ∧ a=9)) ∧
    ∃ P5 w, word 5++R 5=P5++[w,2] ∧
      ((w=0 ∧ exitCarry P5 0=1) ∨
       (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0)) ∧
      ∃ P7 g, word 7++R 7=P7++[g] ∧
        exitCarry P7 (lowInAt 0 7)=0 ∧ (g=5 ∨ g=7) := by
  apply returning_full_four_thirteen_options k R hk h (word 0++P) a j hj
  rw [hroot,List.append_assoc]

#print axioms returning_phase5_one_two_impossible
#print axioms returning_full_four_thirteen_options
#print axioms returning_cap_four_thirteen_options
end NeutralNineCap.EightBulkFourThirteenOneTwo
