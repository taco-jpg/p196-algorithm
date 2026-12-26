import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenThreeFivesPredecessors

/-! The zero predecessor of the original13,5,5,5,1,4 root is impossible.
The longer opening rows force a second zero. The actual closing prefix
cannot contain those two zeros: its last reverse inlet is1, not0. -/
namespace NeutralNineCap.EightBulkZeroThirteenThreeFivesExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiveFivePredecessors
open NeutralNineCap.EightBulkFiveFiveClosing
open NeutralNineCap.EightBulkThirteenThreeFivesPredecessors
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingZeroThirteenFiveValues" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenThreeFivesPredecessors
    `NeutralNineCap.EightBulkThirteenThreeFivesPredecessors.five_values))

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem zero_option (c A : Nat) (h : RootOptions 0 c A) : A=4 := by
  rcases h with h0|h5|h9
  · exact h0.2
  · exact False.elim ((by decide : ¬(0=5)) h5.1)
  · exact False.elim ((by decide : ¬(0=9)) h9.1)

private theorem image0 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,0,13,5,5,5,1,4] c 1 0=
      [(v+c)/10+v%10,4,9,10,10,6,5,5] := by
  have hq := quotient_bound v c hv hc
  have hd : ((v+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((v+c)/10)%10=(v+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image1 (B c : Nat) (hz : (B+c)/10=0) :
    oddTail [B,4,9,10,10,6,5] c 5=
      [(B+c)%10+B%10,9,9,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hz]

private theorem image2 (I c : Nat) (hz : (I+c)/10=0) :
    evenTail [I,9,9,1,1,13,10] c 1 0=
      [9+I%10,18,10,2,5,5,2] := by
  simp [evenTail,digits,exitCarry,hz]

private theorem reset_mod (a c : Nat) (hz : (a+c)/10=0) : a%10=a := by
  apply Nat.mod_eq_of_lt
  omega

private theorem reset_nine_plus (I c : Nat) (hz : (9+I+c)/10=0) : I=0 := by
  omega

private theorem reset_zero_image (B c : Nat)
    (hz : (B+c)/10=0) (hi : (B+c)%10+B%10=0) : B=0 := by
  have hbc : B+c<10 := by omega
  have hb : B<10 := by omega
  rw [Nat.mod_eq_of_lt hbc,Nat.mod_eq_of_lt hb] at hi
  omega

private theorem zero_first_image (v c : Nat)
    (h : (v+c)/10+v%10=0) : v=0 := by
  have hz : (v+c)/10=0 := by omega
  have hm : v%10=v := reset_mod v c hz
  rw [hm] at h
  omega

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem twelve_mod (q : Nat) (hq : q≤1) : (12+q)%10=2+q := by
  omega

private theorem closing_prefix_length (p u v : Nat)
    (hvu : v=u+1) (hvp : v=1+(p+3)) : 3≤u := by omega

private theorem thirteen_last (D e : Nat)
    (he : e≤1) (h : 2*D+e=13) : D=6 ∧ e=1 := by
  constructor <;> omega

private theorem aligned_last (P : List Nat) (a l h : Nat) :
    aligned (P++[a]) l h=aligned P l ((a+h)/10)++
      [(a+exitCarry P l)%10+(a+h)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem carry_one_zero_image (E e : Nat)
    (hE : E≤18) (he : e≤1) (hc : (E+e)/10=1)
    (hz : (E+e)%10+E%10=0) : E=10 ∧ e=0 := by
  by_cases hsmall : E≤9
  · have hm : E%10=E := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hz
    omega
  · have hlarge : 10≤E := by omega
    have hm : E%10=E-10 := by omega
    have hme : (E+e)%10=E+e-10 := by omega
    rw [hm,hme] at hz
    constructor <;> omega

private theorem reset_reverse_one_positive (F e : Nat)
    (hz : (F+e)/10=0) : 0<(F+e)%10+(F+1)%10 := by
  have hsum : F+e<10 := by omega
  have hF : F≤9 := by omega
  by_cases hsmall : F≤8
  · have hm : (F+1)%10=F+1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.mod_eq_of_lt hsum,hm]
    omega
  · have h9 : F=9 := by omega
    have hm : (F+1)%10=0 := by rw [h9]
    rw [Nat.mod_eq_of_lt hsum,hm]
    omega

private theorem opening_zero_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (v : Nat)
    (hroot : word 0++R 0=P++[v,0,13,5,5,5,1,4]) : v=0 := by
  have hshort : word 0++R 0=(P++[v])++[0,13,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨A,hA,hprofile⟩ :=
    returning_full_thirteen_three_fives_predecessor k R hk h (P++[v]) 0 hshort
  have hA4 : A=4 := zero_option (exitCarry (P++[v]) 1) A hA
  subst A
  rcases hprofile with
    ⟨Q1,Q2,Q3,_,_,_,hQ1,hQ1carry,hQ2,hQ2carry,hQ3,hQ3carry,_,_,_,_,_⟩
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[v,0,13,5,5,5,1,4] at hroot
  change X 1=Q1++[4,9,10,10,6,5] at hQ1
  change X 2=Q2++[9,9,1,1,13,10] at hQ2
  change X 3=Q3++[18,10,2,5,5] at hQ3
  have hv18 : v≤18 := hW.source_bounded 0 (by decide) v (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
  let B := (v+c0)/10+v%10
  obtain ⟨P1,hw0⟩ := even_window_split P [0,13,5,5,5,1,4] v (C 0) 1 0 9
  have h1 : X 1=P1++[B,4,9,10,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
    change P1++evenTail [v,0,13,5,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [image0 v c0 hv18 hc0] at he
    have hh : (P1++[B,4,9,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQ1P : Q1=P1++[B] := by
    have hh : Q1++[4,9,10,10,6,5]=(P1++[B])++[4,9,10,10,6,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hreset1 : (B+c1)/10=0 := by
    have hh := hQ1carry
    rw [hQ1P,exit_append] at hh
    change (B+c1)/10=0 at hh
    exact hh
  let I := (B+c1)%10+B%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [B,4,9,10,10,6,5] (C 1) 5
  have h2 : X 2=P2++[I,9,9,1,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [B,4,9,10,10,6,5] c1 5=X 2++[10] at he
    rw [image1 B c1 hreset1] at he
    have hh : (P2++[I,9,9,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [I,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQ2P : Q2=P2++[I] := by
    have hh : Q2++[9,9,1,1,13,10]=(P2++[I])++[9,9,1,1,13,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ2.symm.trans h2
    exact List.append_cancel_right hh
  let c2 := exitCarry P2 (C 2)
  have hreset2 : (I+c2)/10=0 := by
    have hh := hQ2carry
    rw [hQ2P,exit_append] at hh
    change (I+c2)/10=0 at hh
    exact hh
  have hImod : I%10=I := reset_mod I c2 hreset2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [9,9,1,1,13,10] I (C 2) 1 0 9
  have h3 : X 3=P3++[9+I,18,10,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change P3++evenTail [I,9,9,1,1,13,10] c2 1 0=X 3++[2] at he
    rw [image2 I c2 hreset2,hImod] at he
    have hh : (P3++[9+I,18,10,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQ3P : Q3=P3++[9+I] := by
    have hh : Q3++[18,10,2,5,5]=(P3++[9+I])++[18,10,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hreset3 : (9+I+c3)/10=0 := by
    have hh := hQ3carry
    rw [hQ3P,exit_append] at hh
    change (9+I+c3)/10=0 at hh
    exact hh
  have hI0 : I=0 := reset_nine_plus I c3 hreset3
  have hB0 : B=0 := reset_zero_image B c1 hreset1 hI0
  exact zero_first_image v c0 hB0

private theorem closing_double_zero_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[0,0,13,5,5,5,1,4]) : False := by
  have hshort : word 0++R 0=(P++[0,0,13])++[5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨U,V,a,hX,_,hY,_,hV,hprefix,hopts⟩ :=
    returning_full_five_five_extended_closing k R hk h (P++[0,0,13]) 5 hshort
  obtain ⟨ha12,hn0⟩ :=
    existingZeroThirteenFiveValues a (exitCarry U 1) (exitCarry V 0) hopts
  subst a
  obtain ⟨hXb,hYb,_,_,_⟩ := existingClosingActualWindows k R hk h
  have hUb : bounded U := fun z hz => hXb z (by
    rw [hX]
    exact List.mem_append_left _ hz)
  have hVb : bounded V := fun z hz => hYb z (by
    rw [hY]
    exact List.mem_append_left _ hz)
  let q := exitCarry U 1
  have hq : q≤1 := exit_bound U 1 (by decide) hUb
  change V=window U 1 1 [(12+q)%10] [highA 302] [] at hV
  rw [twelve_mod q hq] at hV
  have hprefix' : aligned V 0 0=[9]++(P++[0,0,13]) := by
    simpa only [Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv] using hprefix
  have hVlen : V.length=U.length+1 := by
    rw [hV]
    simp [window,digits_length,Nat.add_comm]
  have hVPlen : V.length=1+(P.length+3) := by
    have hh := congrArg List.length hprefix'
    simpa [NeutralRunInverse.aligned,digits_length,Nat.add_comm,Nat.add_left_comm,
      Nat.add_assoc] using hh
  have hU3 : 3≤U.length :=
    closing_prefix_length P.length U.length V.length hVlen hVPlen
  rcases List.eq_nil_or_concat U with hu0|⟨S,t,hU⟩
  · rw [hu0] at hU3
    exact False.elim ((by decide : ¬(3≤0)) hU3)
  · rw [List.concat_eq_append] at hU
    let p := exitCarry S 1
    let T := window S 1 ((t+1)/10) [(t+p)%10] [highA 302] []
    let D := 2+q+(t+1)%10
    have hVT : V=T++[D] := by
      calc
        V=window U 1 1 [2+q] [highA 302] [] := hV
        _=window (S++[t]) 1 1 [2+q] [highA 302] [] := by rw [hU]
        _=T++[D] := existingThreeFivesPaddedWindow S t 1 (2+q) (highA 302)
    have hTb : bounded T := fun z hz => hVb z (by
      rw [hVT]
      exact List.mem_append_left _ hz)
    have he : exitCarry T 0≤1 := exit_bound T 0 (by decide) hTb
    have hreset : (D+exitCarry T 0)/10=0 := by
      have hh := hn0
      rw [hVT,exit_append] at hh
      change (D+exitCarry T 0)/10=0 at hh
      exact hh
    have hrootimage : aligned T 0 0++[2*D+exitCarry T 0]=
        (([9]++P)++[0,0])++[13] := by
      have hh : aligned T 0 0++[2*D+exitCarry T 0]=[9]++(P++[0,0,13]) := by
        calc
          aligned T 0 0++[2*D+exitCarry T 0]=aligned (T++[D]) 0 0 :=
            (existingThreeFivesAlignedReset T D hreset).symm
          _=aligned V 0 0 := by rw [hVT]
          _=[9]++(P++[0,0,13]) := hprefix'
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    have hD13 : 2*D+exitCarry T 0=13 :=
      last_cell_eq _ _ _ _ hrootimage
    obtain ⟨_,he1⟩ := thirteen_last D (exitCarry T 0) he hD13
    have hTprefix : aligned T 0 0=([9]++P)++[0,0] := by
      have hh : aligned T 0 0++[13]=((([9]++P)++[0,0])++[13]) := by
        simpa only [hD13] using hrootimage
      exact List.append_cancel_right hh
    rcases List.eq_nil_or_concat T with ht0|⟨K,E,hT⟩
    · rw [ht0] at he1
      change (0 : Nat)=1 at he1
      exact Nat.noConfusion he1
    · rw [List.concat_eq_append] at hT
      have hE18 : E≤18 := hTb E (by rw [hT]; simp)
      have hKb : bounded K := fun z hz => hTb z (by
        rw [hT]
        exact List.mem_append_left _ hz)
      have hke : exitCarry K 0≤1 := exit_bound K 0 (by decide) hKb
      have hEcarry : (E+exitCarry K 0)/10=1 := by
        have hh := he1
        rw [hT,exit_append] at hh
        change (E+exitCarry K 0)/10=1 at hh
        exact hh
      have hKimage : aligned K 0 (E/10)++
          [(E+exitCarry K 0)%10+E%10]=(([9]++P)++[0])++[0] := by
        calc
          aligned K 0 (E/10)++[(E+exitCarry K 0)%10+E%10]=
              aligned (K++[E]) 0 0 := by
                simpa only [Nat.add_zero] using (aligned_last K E 0 0).symm
          _=aligned T 0 0 := by rw [hT]
          _=(([9]++P)++[0])++[0] := by
            simpa only [List.append_assoc,List.cons_append,List.nil_append] using hTprefix
      have hEzero : (E+exitCarry K 0)%10+E%10=0 :=
        last_cell_eq _ _ _ _ hKimage
      obtain ⟨hE10,hKzero⟩ :=
        carry_one_zero_image E (exitCarry K 0) hE18 hke hEcarry hEzero
      have hKprefix : aligned K 0 1=([9]++P)++[0] := by
        have hh : aligned K 0 1++[0]=((([9]++P)++[0])++[0]) := by
          simpa only [hE10,hKzero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hKimage
        exact List.append_cancel_right hh
      rcases List.eq_nil_or_concat K with hk0|⟨L,F,hK⟩
      · rw [hk0] at hKprefix
        change ([] : List Nat)=9::(P++[0]) at hKprefix
        cases hKprefix
      · rw [List.concat_eq_append] at hK
        have hFreset : (F+exitCarry L 0)/10=0 := by
          have hh := hKzero
          rw [hK,exit_append] at hh
          change (F+exitCarry L 0)/10=0 at hh
          exact hh
        have hFimage : aligned L 0 ((F+1)/10)++
            [(F+exitCarry L 0)%10+(F+1)%10]=([9]++P)++[0] := by
          calc
            aligned L 0 ((F+1)/10)++[(F+exitCarry L 0)%10+(F+1)%10]=
                aligned (L++[F]) 0 1 := (aligned_last L F 0 1).symm
            _=aligned K 0 1 := by rw [hK]
            _=([9]++P)++[0] := hKprefix
        have hFzero : (F+exitCarry L 0)%10+(F+1)%10=0 :=
          last_cell_eq _ _ _ _ hFimage
        exact (Nat.ne_of_gt (reset_reverse_one_positive F (exitCarry L 0) hFreset)) hFzero

private theorem root_prefix_nonempty (R0 P : List Nat)
    (hroot : word 0++R0=P++[0,13,5,5,5,1,4]) : 1≤P.length := by
  have hbulk : (word 0).length=8 := by rfl
  have hh := congrArg List.length hroot
  simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hh
  omega

/-- The zero predecessor before13,5,5,5,1,4 is excluded on the complete
original returning family, with its actual opening and closing prefixes. -/
theorem no_returning_full_zero_thirteen_three_fives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[0,13,5,5,5,1,4]) : False := by
  have hPpos : 1≤P.length := root_prefix_nonempty (R 0) P hroot
  rcases List.eq_nil_or_concat P with hp0|⟨Q,v,hP⟩
  · rw [hp0] at hPpos
    exact False.elim ((by decide : ¬(1≤0)) hPpos)
  · rw [List.concat_eq_append] at hP
    have hext : word 0++R 0=Q++[v,0,13,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hv0 := opening_zero_predecessor k R hk h Q v hext
    have hzero : word 0++R 0=Q++[0,0,13,5,5,5,1,4] := by
      simpa only [hv0] using hext
    exact closing_double_zero_impossible k R hk h Q hzero

theorem no_returning_cap_zero_thirteen_three_fives
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[0,13,5,5,5,1,4]) : False := by
  apply no_returning_full_zero_thirteen_three_fives k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

/-- The two surviving alternatives retain their original actual profile
and, in the nine branch, the actual inlet after the complete prefix. -/
theorem returning_full_thirteen_three_fives_nonzero_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : word 0++R 0=P++[w,13,5,5,5,1,4]) :
    (w=5 ∧ OpeningProfile R 9) ∨
      (w=9 ∧ exitCarry P 1=1 ∧ OpeningProfile R 4) := by
  obtain ⟨A,hA,hprofile⟩ :=
    returning_full_thirteen_three_fives_predecessor k R hk h P w hroot
  rcases hA with ⟨hw0,_⟩|⟨hw5,hA9⟩|⟨hw9,hc1,hA4⟩
  · have hs : word 0++R 0=P++[0,13,5,5,5,1,4] := by
      simpa only [hw0] using hroot
    exact False.elim (no_returning_full_zero_thirteen_three_fives k R hk h P hs)
  · exact Or.inl ⟨hw5,by simpa only [hA9] using hprofile⟩
  · exact Or.inr ⟨hw9,hc1,by simpa only [hA4] using hprofile⟩

#print axioms no_returning_full_zero_thirteen_three_fives
#print axioms no_returning_cap_zero_thirteen_three_fives
#print axioms returning_full_thirteen_three_fives_nonzero_options
end NeutralNineCap.EightBulkZeroThirteenThreeFivesExclusion
