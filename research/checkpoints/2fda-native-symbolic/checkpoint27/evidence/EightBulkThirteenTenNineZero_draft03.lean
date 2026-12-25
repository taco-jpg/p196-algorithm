import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenTenZeroThree

/-! The candidate nine before the surviving zero/three root branch is
incompatible with its actual opening and closing prefixes. Both inverse
cases at the final nine boundary are retained. No new return is formed. -/
namespace NeutralNineCap.EightBulkThirteenTenNineZero
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "nineZeroEvenSix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
    `NeutralNineCap.EightBulkThirteenTenClosingRestriction.even_six_image))

macro "nineZeroOddFive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
    `NeutralNineCap.EightBulkThirteenTenClosingRestriction.odd_five_image))

macro "nineZeroMiddleInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenClosingRestriction
    `NeutralNineCap.EightBulkThirteenTenClosingRestriction.middle_inverse))

macro "nineZeroInverse" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenZeroThree
    `NeutralNineCap.EightBulkThirteenTenZeroThree.zero_three_inverse))

macro "nineZeroSplitPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenZeroThree
    `NeutralNineCap.EightBulkThirteenTenZeroThree.split_pair))

macro "nineZeroPositive" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenZeroThree
    `NeutralNineCap.EightBulkThirteenTenZeroThree.preceding_output_positive))

macro "nineZeroOddOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors
    `NeutralNineCap.EightBulkThirteenTenThreePredecessors.odd_one))

macro "nineZeroEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors
    `NeutralNineCap.EightBulkThirteenTenThreePredecessors.even_two))

macro "nineZeroOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors
    `NeutralNineCap.EightBulkThirteenTenThreePredecessors.odd_three))

macro "nineZeroEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors
    `NeutralNineCap.EightBulkThirteenTenThreePredecessors.even_four))

macro "nineZeroPhaseFiveOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenTenThreePredecessors
    `NeutralNineCap.EightBulkThirteenTenThreePredecessors.phase5_previous_options))

private theorem even_six_zero_three_inverse (u v r c : Nat)
    (hu : u≤18) (hv : v≤18) (hr : r=1 ∨ r=10) (hc : c≤1)
    (hE : (v+(u+c)/10)%10+(u+(v+r/10)/10)%10=10)
    (hD : (r+(v+(u+c)/10)/10)%10+(v+r/10)%10=1) :
    u=9 ∧ v=0 ∧ c=1 := by
  have hq : (u+c)/10≤1 := by omega
  have hi := (nineZeroMiddleInverse v r ((u+c)/10) 1 hv hr hq hD.symm).1 rfl
  have hv0 : v=0 := by
    rcases hi with h0|⟨h9,hr10,hq1⟩
    · exact h0
    · have hm : (u+1)%10≤9 := by omega
      simp only [h9,hr10,hq1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
        Nat.zero_add] at hE
      omega
  have hqm : ((u+c)/10)%10=(u+c)/10 := Nat.mod_eq_of_lt (by omega)
  have he : (u+c)/10+u%10=10 := by
    rcases hr with hr|hr <;>
      simpa only [hv0,hr,Nat.zero_add,Nat.reduceDiv,Nat.add_zero,hqm] using hE
  have hm : u%10≤9 := by omega
  have hu9 : u=9 := by omega
  exact ⟨hu9,hv0,by omega⟩

private theorem actual_zero_three_closing_witness
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[0,3,13,10,1,4]) :
    ∃ H V r,
      word (304*k-2)++R (304*k-2)=H++[9,0,r,5,9,10] ∧
      exitCarry H 1=1 ∧
      word (304*k-1)++R (304*k-1)=V++[10,1,6,15,0] ∧
      exitCarry V 0=0 ∧ (r=1 ∨ r=10) := by
  let z : Nat := 0
  let a : Nat := 3
  obtain ⟨hXb,hYb,_,he,ho⟩ := tenProfileClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  obtain ⟨P,W,r,hX,hY,hr,hW0⟩ :=
    EightBulkTenClosingProfile.returning_full_nonexceptional_closing_profile
      k R hk h (P0++[z,a]) 0 (by decide) (by
        simpa only [Nat.add_zero,List.append_assoc,List.cons_append,List.nil_append] using hroot)
  change X=P++[r,5,9,10] at hX
  change Y=W++[6,15,0] at hY
  have hw : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hlen : 8≤X.length := by
    dsimp only [X]
    rw [hw]
    simp
  have hPlen : 4≤P.length := by
    have hl := congrArg List.length hX
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨Q,v,hP⟩ : ∃ Q v, P=Q++[v] := by
    rcases List.eq_nil_or_concat P with hp|⟨Q,v,hp⟩
    · simp only [hp,List.length_nil] at hPlen
      omega
    · exact ⟨Q,v,by simpa only [List.concat_eq_append] using hp⟩
  have hQlen : 3≤Q.length := by
    rw [hP,List.length_append] at hPlen
    change 4≤Q.length+1 at hPlen
    omega
  obtain ⟨H,u,hQ⟩ : ∃ H u, Q=H++[u] := by
    rcases List.eq_nil_or_concat Q with hq|⟨H,u,hq⟩
    · simp only [hq,List.length_nil] at hQlen
      omega
    · exact ⟨H,u,by simpa only [List.concat_eq_append] using hq⟩
  have hX6 : X=H++[u,v,r,5,9,10] := by
    simpa only [hP,hQ,List.append_assoc,List.singleton_append] using hX
  have hu : u≤18 := hXb u (by change u∈X; rw [hX6]; simp)
  have hv : v≤18 := hXb v (by change v∈X; rw [hX6]; simp)
  let c := exitCarry H 1
  have hc : c≤1 := exit_bound H 1 (by decide) (by
    intro t ht
    apply hXb t
    change t∈X
    rw [hX6]
    exact List.mem_append_left _ ht)
  let q := (u+c)/10
  let E := (v+q)%10+(u+(v+r/10)/10)%10
  let D := (r+(v+q)/10)%10+(v+r/10)%10
  obtain ⟨V,hwE⟩ := even_window_split H [v,r,5,9,10] u 1 1 0 (highA 302)
  have hY5 : Y=V++[E,D,6,15,0] := by
    have hh := hwE.symm.trans (by simpa only [hX6,Nat.zero_add] using he)
    change V++evenTail [u,v,r,5,9,10] c 1 0=Y++[2] at hh
    rw [nineZeroEvenSix u v r c hu hv hc hr] at hh
    have hh' : (V++[E,D,6,15,0])++[2]=Y++[2] := by
      simpa only [E,D,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hWV : W=V++[E,D] := by
    have hh : W++[6,15,0]=(V++[E,D])++[6,15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hY.symm.trans hY5
    exact List.append_cancel_right hh
  have hEb : E≤18 := hYb E (by change E∈Y; rw [hY5]; simp)
  let n := exitCarry V 0
  have hn : n≤1 := exit_bound V 0 (by decide) (by
    intro t ht
    apply hYb t
    change t∈Y
    rw [hY5]
    exact List.mem_append_left _ ht)
  have hreset : D+(E+n)/10<10 := by
    rw [hWV,exit_append] at hW0
    change (D+(E+n)/10)/10=0 at hW0
    omega
  obtain ⟨U,hwO⟩ := odd_window_split V [E,D,6,15,0] 0 2
  have hraw : U++[(E+n)%10+E%10,2*D+(E+n)/10,13,10,1,4]=
      [9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY5] using ho)
    change U++oddTail [E,D,6,15,0] n 2=[9]++(word 0++R 0) at hh
    rw [nineZeroOddFive E D n hreset] at hh
    exact hh
  have hpair : (U++[(E+n)%10+E%10])++[2*D+(E+n)/10]=
      (([9]++P0)++[z])++[a] := by
    have hh : ((U++[(E+n)%10+E%10])++[2*D+(E+n)/10])++[13,10,1,4]=
        ((([9]++P0)++[z])++[a])++[13,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hraw
    exact List.append_cancel_right hh
  have haeq : 2*D+(E+n)/10=a := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hpair
  rw [haeq] at hpair
  have hprefix := List.append_cancel_right hpair
  have hzeq : (E+n)%10+E%10=z := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hprefix
  obtain ⟨hE10,hD1,hn0⟩ := nineZeroInverse E D n hEb hn hzeq haeq
  obtain ⟨hu9,hv0,hc1⟩ := even_six_zero_three_inverse u v r c hu hv hr hc hE10 hD1
  exact ⟨H,V,r,by simpa only [hu9,hv0] using hX6,hc1,
    by simpa only [hE10,hD1] using hY5,hn0,hr⟩

private theorem first_nine_zero (c : Nat) (hc : c≤1) :
    evenTail [9,0,3,13,10,1,4] c 1 0=[9+c,3,7,5,2,5,5] := by
  have hq : (9+c)/10=c := by omega
  have hcm : c%10=c := Nat.mod_eq_of_lt (by omega)
  have hcd : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hcm,hcd] <;> omega

private theorem first_preceding_zero (y l : Nat)
    (hy : y≤9) (hreset : (y+l)/10=0) :
    evenTail [y,9,0,3,13,10,1,4] l 1 0=
      [9+y,9,3,7,5,2,5,5] := by
  have hym : y%10=y := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hreset,hym]

private theorem opening_nine_forces_zero_prefix
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[9,0,3,13,10,1,4]) :
    ∃ Q, P0=Q++[0] := by
  have hs : word 0++R 0=(P0++[9])++[0,3,13,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨b,hb,P1,P3,P5,hs1,hcP1,hs3,hcP3,hs5,hcP5,hcases⟩ :=
    EightBulkThirteenTenThreePredecessors.returning_full_three_twelve_predecessors
      k R hk h (P0++[9]) 0 3 (Or.inl rfl) hs
  have hb0 : b=0 := by
    rcases hcases with h0|h1
    · exact h0.1
    · rcases h1.2 with hz|hz <;> omega
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have bound (t : Nat) (ht : t<7) (P S : List Nat)
      (hX : X t=P++S) : exitCarry P (C t)≤1 :=
    exit_bound P (C t) (hW.low_binary t ht) (by
      intro a ha
      apply hW.source_bounded t ht a
      rw [hX]
      exact List.mem_append_left _ ha)
  have h0 : X 0=P0++[9,0,3,13,10,1,4] := hroot
  let c0 := exitCarry P0 (C 0)
  have hc0 : c0≤1 := bound 0 (by decide) P0 _ h0
  obtain ⟨Z1,hw0⟩ := even_window_split P0 [0,3,13,10,1,4] 9 (C 0) 1 0 9
  have h1big : X 1=Z1++[9+c0,3,7,5,2,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Z1++evenTail [9,0,3,13,10,1,4] c0 1 0=X 1++[5] at he
    rw [first_nine_zero c0 hc0] at he
    have hh : (Z1++[9+c0,3,7,5,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let Q1 := Z1++[9+c0]
  let L : Nat := 3
  have h1 : X 1=Q1++[L,7,5,2,5] := by
    simpa only [Q1,L,List.append_assoc,List.singleton_append] using h1big
  have hpref1 : P1=Q1++[L] := by
    have hh : P1++[7,5,2,5]=(Q1++[L])++[7,5,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry Q1 (C 1)
  have hc1 : c1≤1 := bound 1 (by decide) Q1 _ h1
  have hLq : (L+c1)/10=b := by
    have ht := hcP1
    rw [hpref1,exit_append] at ht
    exact ht
  let T := (L+c1)%10+L%10
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [L,7,5,2,5] (C 1) 5
  have h2 : X 2=Q2++[T,14+b,10,4,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change Q2++oddTail [L,7,5,2,5] c1 5=X 2++[10] at he
    rw [nineZeroOddOne L b c1 hb hLq] at he
    have hh : (Q2++[T,14+b,10,4,10])++[10]=X 2++[10] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hT : T≤18 := hW.source_bounded 2 (by decide) T (by rw [h2]; simp)
  let c2 := exitCarry Q2 (C 2)
  have hc2 : c2≤1 := bound 2 (by decide) Q2 _ h2
  let U := 4+b+(T+c2)/10+(T+1)%10
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [14+b,10,4,10] T (C 2) 1 0 9
  have h3 : X 3=Q3++[U,6+b,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [T,14+b,10,4,10] c2 1 0=X 3++[2] at he
    rw [nineZeroEvenTwo T b c2 hT hb hc2] at he
    have hh : (Q3++[U,6+b,5,5])++[2]=X 3++[2] := by
      simpa only [U,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref3 : P3=Q3++[U] := by
    have hh : P3++[6+b,5,5]=(Q3++[U])++[6+b,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry Q3 (C 3)
  have hc3 : c3≤1 := bound 3 (by decide) Q3 _ h3
  have hUq : (U+c3)/10=1-b := by
    have ht := hcP3
    rw [hpref3,exit_append] at ht
    exact ht
  let N := (U+c3)%10+U%10
  obtain ⟨Q4,hw3⟩ := odd_window_split Q3 [U,6+b,5,5] (C 3) 2
  have h4 : X 4=Q4++[N,13+b,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change Q4++oddTail [U,6+b,5,5] c3 2=X 4++[4] at he
    rw [nineZeroOddThree U b c3 hb hUq] at he
    have hh : (Q4++[N,13+b,10,10])++[4]=X 4++[4] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hN : N≤18 := hW.source_bounded 4 (by decide) N (by rw [h4]; simp)
  let c4 := exitCarry Q4 (C 4)
  have hc4 : c4≤1 := bound 4 (by decide) Q4 _ h4
  let F := 3+b+(N+c4)/10+(N+1)%10
  obtain ⟨Q5,hw4⟩ := even_window_split Q4 [13+b,10,10] N (C 4) 0 4 9
  have h5 : X 5=Q5++[F,5+b,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change Q5++evenTail [N,13+b,10,10] c4 0 4=X 5++[5] at he
    rw [nineZeroEvenFour N b c4 hN hb hc4] at he
    have hh : (Q5++[F,5+b,2])++[5]=X 5++[5] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref5 : P5=Q5++[F] := by
    have hh : P5++[5+b,2]=(Q5++[F])++[5+b,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hs5.symm.trans h5
    exact List.append_cancel_right hh
  have hsource5 : wordAt 0 5++R 5=Q5++[F,5+b,2] := h5
  have hreset5 : exitCarry (Q5++[F]) (lowInAt 0 5)=0 := by
    change exitCarry (Q5++[F]) 0=0
    simpa only [hpref5] using hcP5
  have hsteps : ∀ t, 5≤t → t≤12 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _htlo hthi
    simpa only [wordAt_time,right_frame_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (by omega))
  have hFopts := nineZeroPhaseFiveOptions 0 R Q5 F b hb hsource5 hreset5 hsteps
  have hTval : T=6+c1 := by
    have hm : (3+c1)%10=3+c1 := Nat.mod_eq_of_lt (by omega)
    dsimp only [T,L]
    rw [hm]
    omega
  have hUval : U=11+c1 := by
    have hq : (T+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    dsimp only [U]
    rw [hb0,hq,hm]
    omega
  have hNval : N=2+2*c1+c3 := by
    have hm : (U+c3)%10=U+c3-10 := by omega
    have hm' : U%10=U-10 := by omega
    dsimp only [N]
    rw [hm,hm']
    omega
  have hFval : F=6+2*c1+c3 := by
    have hq : (N+c4)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (N+1)%10=N+1 := Nat.mod_eq_of_lt (by omega)
    dsimp only [F]
    rw [hb0,hq,hm]
    omega
  have hc10 : c1=0 := by
    rcases hFopts with ⟨_,ho⟩|⟨hx,_⟩ <;> omega
  change exitCarry (Z1++[9+c0]) 0=0 at hc10
  rw [exit_append] at hc10
  change (9+c0+exitCarry Z1 0)/10=0 at hc10
  have hc00 : c0=0 := by omega
  have hZ10 : exitCarry Z1 0=0 := by omega
  have hPlen : 1≤P0.length := by
    have hl := congrArg List.length hroot
    have hbulk : (word 0).length=8 := by rfl
    simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨Q,y,hP⟩ : ∃ Q y, P0=Q++[y] := by
    rcases List.eq_nil_or_concat P0 with hp|⟨Q,y,hp⟩
    · simp only [hp,List.length_nil] at hPlen
      omega
    · exact ⟨Q,y,by simpa only [List.concat_eq_append] using hp⟩
  let l := exitCarry Q 1
  have hyq : (y+l)/10=0 := by
    have hc : exitCarry P0 1=0 := hc00
    simpa only [hP,exit_append,exitCarry] using hc
  have hy : y≤9 := by omega
  have h0ext : X 0=Q++[y,9,0,3,13,10,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using h0
  obtain ⟨W1,hw0ext⟩ := even_window_split Q [9,0,3,13,10,1,4] y (C 0) 1 0 9
  have h1ext : X 1=W1++[9+y,9,3,7,5,2,5] := by
    have he := hw0ext.symm.trans (by simpa only [h0ext,Nat.zero_add] using hW.window0)
    change W1++evenTail [y,9,0,3,13,10,1,4] l 1 0=X 1++[5] at he
    rw [first_preceding_zero y l hy hyq] at he
    have hh : (W1++[9+y,9,3,7,5,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hZ1 : Z1=W1++[9+y] := by
    have hh : Z1++[9,3,7,5,2,5]=(W1++[9+y])++[9,3,7,5,2,5] := by
      simpa only [hc00,Nat.add_zero,List.append_assoc,List.singleton_append] using h1big.symm.trans h1ext
    exact List.append_cancel_right hh
  rw [hZ1,exit_append] at hZ10
  change (9+y+exitCarry W1 0)/10=0 at hZ10
  have hy0 : y=0 := by omega
  exact ⟨Q,by simpa only [hy0] using hP⟩

private theorem odd_seven_image (t s l : Nat)
    (hreset : s+(t+l)/10<10) :
    oddTail [t,s,10,1,6,15,0] l 2=
      [(t+l)%10+(t+(s+1)/10)%10,
       (s+(t+l)/10)%10+(s+1)%10,0,3,13,10,1,4] := by
  have hq : (s+(t+l)/10)/10=0 := Nat.div_eq_of_lt hreset
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem odd_zero_nine_inverse (t s l : Nat)
    (ht : t≤18) (hl : l≤1) (hreset : s+(t+l)/10<10)
    (hzero : (t+l)%10+(t+(s+1)/10)%10=0)
    (hnine : (s+(t+l)/10)%10+(s+1)%10=9) :
    t=0 ∧ s=4 ∧ l=0 := by
  have hm : (t+l)/10≤1 := by omega
  have hsm : (s+(t+l)/10)%10=s+(t+l)/10 := Nat.mod_eq_of_lt hreset
  by_cases hs9 : s=9
  · have hq : (t+l)/10=0 := by omega
    have hpos := nineZeroPositive t l (by omega)
    have hbad : (t+l)%10+(t+1)%10=0 := by
      simpa only [hs9,Nat.reduceAdd,Nat.reduceDiv] using hzero
    omega
  · have hs8 : s≤8 := by omega
    have hsr : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
    rw [hsm,hsr] at hnine
    have hs4 : s=4 := by omega
    have hq : (t+l)/10=0 := by omega
    have htr : (t+l)%10=t+l := Nat.mod_eq_of_lt (by omega)
    have htm : t%10=t := Nat.mod_eq_of_lt (by omega)
    simp only [hs4,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,htr,htm] at hzero
    exact ⟨by omega,hs4,by omega⟩

private theorem even_eight_image (a j r c : Nat)
    (hr : r=1 ∨ r=10) (hj : (j+(a+c)/10)/10=1) :
    evenTail [a,j,9,0,r,5,9,10] c 1 0=
      [(j+(a+c)/10)%10+(a+j/10)%10,j%10,10,1,6,15,0,2] := by
  rcases hr with rfl|rfl <;>
    simp [evenTail,digits,exitCarry,hj]

private theorem even_zero_four_impossible (a j c : Nat)
    (ha : a≤18) (hc : c≤1) (hj : (j+(a+c)/10)/10=1)
    (hzero : (j+(a+c)/10)%10+(a+j/10)%10=0)
    (hfour : j%10=4) : False := by
  have hq : (a+c)/10≤1 := by omega
  have hj14 : j=14 := by omega
  have hm : (j+(a+c)/10)%10=4+(a+c)/10 := by omega
  omega

private theorem closing_zero_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat)
    (hroot : word 0++R 0=P0++[0,9,0,3,13,10,1,4]) : False := by
  have hs : word 0++R 0=(P0++[0,9])++[0,3,13,10,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨H,V,r,hX,hHcarry,hY,hVcarry,hr⟩ :=
    actual_zero_three_closing_witness k R hk h (P0++[0,9]) hs
  obtain ⟨hXb,hYb,_hYend,he,ho⟩ := tenProfileClosingWindows k R hk h
  let X := word (304*k-2)++R (304*k-2)
  let Y := word (304*k-1)++R (304*k-1)
  change X=H++[9,0,r,5,9,10] at hX
  change Y=V++[10,1,6,15,0] at hY
  change window X 1 1 [exitCarry X 1] [highA 302] []=Y++[2] at he
  change window Y 0 0 [2+exitCarry Y 0] [] [2]=[9]++(word 0++R 0) at ho
  have hwordX : word (304*k-2)=[9,0,16,5,8,3,11,14] := by
    have hm : (304*k-2)%304=302 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hwordY : word (304*k-1)=[4,10,7,12,13,11,5,7] := by
    have hm : (304*k-1)%304=303 := by omega
    simp only [word,shift,phase,hm] <;> rfl
  have hXlen : 8≤X.length := by
    dsimp only [X]
    rw [hwordX]
    simp
  have hYlen : 8≤Y.length := by
    dsimp only [Y]
    rw [hwordY]
    simp
  have hHlen : 2≤H.length := by
    have hl := congrArg List.length hX
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hVlen : 2≤V.length := by
    have hl := congrArg List.length hY
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨Z,t,s,hV⟩ := nineZeroSplitPair V hVlen
  have hY7 : Y=Z++[t,s,10,1,6,15,0] := by
    simpa only [hV,List.append_assoc,List.cons_append,List.nil_append] using hY
  have ht : t≤18 := hYb t (by change t∈Y; rw [hY7]; simp)
  let l := exitCarry Z 0
  have hl : l≤1 := exit_bound Z 0 (by decide) (by
    intro a ha
    apply hYb a
    change a∈Y
    rw [hY7]
    exact List.mem_append_left _ ha)
  have hreset : s+(t+l)/10<10 := by
    rw [hV,exit_append] at hVcarry
    change (s+(t+l)/10)/10=0 at hVcarry
    omega
  let A := (t+l)%10+(t+(s+1)/10)%10
  let B := (s+(t+l)/10)%10+(s+1)%10
  obtain ⟨U,hwO⟩ := odd_window_split Z [t,s,10,1,6,15,0] 0 2
  have hrawO : U++[A,B,0,3,13,10,1,4]=[9]++(word 0++R 0) := by
    have hh := hwO.symm.trans (by simpa only [hY7] using ho)
    change U++oddTail [t,s,10,1,6,15,0] l 2=[9]++(word 0++R 0) at hh
    rw [odd_seven_image t s l hreset] at hh
    exact hh
  have hpairO : (U++[A])++[B]=(([9]++P0)++[0])++[9] := by
    have hh : ((U++[A])++[B])++[0,3,13,10,1,4]=
        ((([9]++P0)++[0])++[9])++[0,3,13,10,1,4] := by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append] using hrawO
    exact List.append_cancel_right hh
  have hB9 : B=9 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hpairO
  rw [hB9] at hpairO
  have hprefixO := List.append_cancel_right hpairO
  have hA0 : A=0 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hprefixO
  obtain ⟨ht0,hs4,_hl0⟩ := odd_zero_nine_inverse t s l ht hl hreset hA0 hB9
  have hY7zero : Y=Z++[0,4,10,1,6,15,0] := by
    simpa only [ht0,hs4] using hY7
  obtain ⟨K,a,j,hH⟩ := nineZeroSplitPair H hHlen
  have hX8 : X=K++[a,j,9,0,r,5,9,10] := by
    simpa only [hH,List.append_assoc,List.cons_append,List.nil_append] using hX
  have ha : a≤18 := hXb a (by change a∈X; rw [hX8]; simp)
  let c := exitCarry K 1
  have hc : c≤1 := exit_bound K 1 (by decide) (by
    intro v hv
    apply hXb v
    change v∈X
    rw [hX8]
    exact List.mem_append_left _ hv)
  have hj : (j+(a+c)/10)/10=1 := by
    simpa only [hH,exit_append,exitCarry] using hHcarry
  let D := (j+(a+c)/10)%10+(a+j/10)%10
  obtain ⟨W,hwE⟩ := even_window_split K [j,9,0,r,5,9,10] a 1 1 0 (highA 302)
  have hrawE : Y=W++[D,j%10,10,1,6,15,0] := by
    have hh := hwE.symm.trans (by simpa only [hX8,Nat.zero_add] using he)
    change W++evenTail [a,j,9,0,r,5,9,10] c 1 0=Y++[2] at hh
    rw [even_eight_image a j r c hr hj] at hh
    have hh' : (W++[D,j%10,10,1,6,15,0])++[2]=Y++[2] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hpairE : (W++[D])++[j%10]=(Z++[0])++[4] := by
    have hh : ((W++[D])++[j%10])++[10,1,6,15,0]=
        ((Z++[0])++[4])++[10,1,6,15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrawE.symm.trans hY7zero
    exact List.append_cancel_right hh
  have hj4 : j%10=4 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hpairE
  rw [hj4] at hpairE
  have hprefixE := List.append_cancel_right hpairE
  have hD0 : D=0 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) hprefixE
  exact even_zero_four_impossible a j c ha hc hj hD0 hj4

/-- The original opening forces a preceding zero, while the same
original final two windows exclude that longer suffix. -/
theorem returning_full_not_nine_zero_three_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[9,0,3,13,10,1,4]) : False := by
  obtain ⟨Q,hP⟩ := opening_nine_forces_zero_prefix k R hk h P hroot
  apply closing_zero_nine_impossible k R hk h Q
  simpa only [hP,List.append_assoc,List.singleton_append] using hroot

theorem returning_cap_not_nine_zero_three_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[9,0,3,13,10,1,4]) : False := by
  apply returning_full_not_nine_zero_three_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_nine_zero_three_tail
#print axioms returning_cap_not_nine_zero_three_tail
end NeutralNineCap.EightBulkThirteenTenNineZero
