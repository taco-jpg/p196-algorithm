import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenOpeningImages
import P196.NeutralNineCap.EightBulkRootPredecessorAlphabet

/-! Recover the existing six-value predecessor language from actual
phase1 entries of the ten branch. All later rows and prefix exits
belong to the original returned family; no modified root is a return.
The old DoubleNine and RootPredecessorAlphabet suffix arguments are
reused after their first-image steps, without a new finite certificate. -/
namespace NeutralNineCap.EightBulkTenRootAlphabet
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingTenAlphabetEvenZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkDoubleNineTail
    `NeutralNineCap.EightBulkDoubleNineTail.even_zero))

macro "existingTenAlphabetNineOdd" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkDoubleNineTail
    `NeutralNineCap.EightBulkDoubleNineTail.odd_one))

macro "existingTenAlphabetNineEven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkDoubleNineTail
    `NeutralNineCap.EightBulkDoubleNineTail.even_two))

macro "existingTenAlphabetPhaseThreeOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRootPredecessorAlphabet
    `NeutralNineCap.EightBulkRootPredecessorAlphabet.phase_three_options))

macro "existingTenAlphabetRootOptions" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRootPredecessorAlphabet
    `NeutralNineCap.EightBulkRootPredecessorAlphabet.root_options))

/-- Reuse the doubled-nine contradiction from its actual phase1 image. -/
private theorem phase_one_small_nine_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (V1 : List Nat) (s : Nat) (hs : s≤9)
    (hsource : word 1++R 1=V1++[s,9,10,1,2,5]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=V1++[s,9,10,1,2,5] := hsource
  let Q1 := V1++[s,9]
  have hQ1 : word 1++R 1=Q1++[10,1,2,5] := by
    simpa only [Q1,List.append_assoc,List.cons_append,List.nil_append] using h1
  have hroute := EightBulkTenFiveCorridor.phase_one_ten_corridor
    k R hk h Q1 hQ1
  obtain ⟨_Q2,Q3,_Q4,_Q5,_Q6,_Q7,
    _hQ2,hQ3,_hQ4,_hQ5,_hQ6,_hQ7,hcQ1,hcQ3,_hcQ5,_hcQ7⟩ := hroute
  have hprefix1 : Q1=V1++[s,9] := by
    have hh := hQ1.symm.trans h1
    have he : Q1++[10,1,2,5]=(V1++[s,9])++[10,1,2,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact List.append_cancel_right he
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [s,9,10,1,2,5] hx)
  have hafter1 : (9+(s+c1)/10)/10=0 := by
    rw [hprefix1] at hcQ1
    simpa only [exit_append,exitCarry,c1] using hcQ1
  have hqs : (s+c1)/10=0 := by omega
  let z := (s+c1)%10+(s+1)%10
  have hzpos : 1≤z := by
    dsimp only [z]
    omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [s,9,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[z,9,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [s,9,10,1,2,5] c1 5=X 2++[10] at he
    rw [existingTenAlphabetNineOdd s c1 hqs] at he
    have hh : (V2++[z,9,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [z,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hz : z≤18 := by
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    simp
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [z,9,0,3,4,10] hx)
  let q := (z+c2)/10
  let L := z%10+(9+q)%10
  have hq : q≤1 := by dsimp only [q]; omega
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [9,0,3,4,10] z (C 2) 1 0 9
  have h3 : X 3=V3++[L,9+q,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [z,9,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingTenAlphabetNineEven z c2 hq] at he
    have hh : (V3++[L,9+q,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hprefix3 : Q3=V3++[L,9+q] := by
    have hh := hQ3.symm.trans h3
    have he : Q3++[3,7,5]=(V3++[L,9+q])++[3,7,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact List.append_cancel_right he
  let c3 := exitCarry V3 (C 3)
  have hafter3 : (9+q+(L+c3)/10)/10=0 := by
    rw [hprefix3] at hcQ3
    simpa only [exit_append,exitCarry,c3] using hcQ3
  have hq0 : q=0 := by omega
  have hsmall : z≤9 := by
    have hh : (z+c2)/10=0 := hq0
    omega
  have hL : L=z+9 := by
    dsimp only [L]
    rw [hq0,Nat.mod_eq_of_lt (by omega : z<10)]
  rw [hq0,hL] at hafter3
  omega

/-- The ten doubled-nine root has the same actual first image used above.
Only its first-window equality is transported. -/
private theorem returning_full_not_double_nine_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[9,9,0,1,10,4]) : False := by
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    have hb : (word 0).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hb] at hl
    omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hr : X 0=Q++[a,9,9,0,1,10,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  have hfive : word 0++R 0=(Q++[a,9])++[9,0,1,10,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hr
  have hcorr := EightBulkTenFiveCorridor.returning_full_ten_five_corridor
    k R hk h (Q++[a,9]) 9 hfive
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hr]; simp)
  let c0 := exitCarry Q (C 0)
  have hc0 : c0≤1 := exit_bound Q (C 0) (hW.low_binary 0 (by decide)) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [hr]
    exact List.mem_append_left [a,9,9,0,1,10,4] hz)
  have hgate : (9+(a+c0)/10)/10=1 := by
    simpa only [exit_append,exitCarry,c0,C] using hcorr.root_gate.2
  have hqa : (a+c0)/10=1 := by omega
  have hp : X 0=(Q++[a,9,9,0])++[1,10,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hr
  have hOne := existingTenFiveOpening X C (fun _ => 9) hW
    (Q++[a,9,9,0]) hp
  have hw0 : window (Q++[a,9,9,0,1,1,4]) (C 0) 1
      [exitCarry (Q++[a,9,9,0,1,1,4]) (C 0)] [9] []=X 1++[5] := by
    simpa [List.append_assoc] using hOne.window0
  obtain ⟨V1,hV1⟩ := even_window_split Q [9,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=V1++[a%10,9,10,1,2,5] := by
    have he := hV1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change V1++evenTail [a,9,9,0,1,1,4] c0 1 0=X 1++[5] at he
    rw [existingTenAlphabetEvenZero a c0 hqa] at he
    have hh : (V1++[a%10,9,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  exact phase_one_small_nine_impossible k R hk h V1 (a%10) (by omega) h1

/-- The actual phase1 entry has the same six-value language as the
previous one-root proof. Its needed phase3 exit comes from the actual
phase1 corridor, with no hypothesis about a replaced root row. -/
theorem phase_one_small_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (V1 : List Nat) (u : Nat) (hu : u≤8)
    (hsource : word 1++R 1=V1++[u,10,1,2,5]) :
    u∈[0,1,3,5,6,7] := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h1 : X 1=V1++[u,10,1,2,5] := hsource
  have hshort : word 1++R 1=(V1++[u])++[10,1,2,5] := by
    simpa only [List.append_assoc,List.singleton_append] using h1
  have hroute := EightBulkTenFiveCorridor.phase_one_ten_corridor
    k R hk h (V1++[u]) hshort
  obtain ⟨_Q2,Q3,_Q4,_Q5,_Q6,_Q7,
    _hQ2,hQ3,_hQ4,_hQ5,_hQ6,_hQ7,_hcQ1,hcQ3,_hcQ5,_hcQ7⟩ := hroute
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [u,10,1,2,5] hx)
  let v := 2*u+c1+1
  have hv : v≤18 := by dsimp only [v]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [u,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[v,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [u,10,1,2,5] c1 5=X 2++[10] at he
    rw [existingRootAlphabetOddOne u c1 hu hc1] at he
    have hh : (V2++[v,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [v,0,3,4,10] hx)
  let d := v%10+(v+c2)/10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [0,3,4,10] v (C 2) 1 0 9
  have h3 : X 3=V3++[d,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [v,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [existingRootAlphabetEvenTwo v c2 hv hc2] at he
    have hh : (V3++[d,3,7,5])++[2]=X 3++[2] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry V3 (C 3)
  have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [d,3,7,5] hx)
  have hprefix3 : Q3=V3++[d] := by
    have hh := hQ3.symm.trans h3
    have he : Q3++[3,7,5]=(V3++[d])++[3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hh
    exact List.append_cancel_right he
  have hq3 : (d+c3)/10=0 := by
    rw [hprefix3] at hcQ3
    simpa only [exit_append,exitCarry,c3] using hcQ3
  have hsmall : d+c3≤9 := by omega
  have hd : d≤18 := by omega
  let w := 2*d+c3
  have hw : w≤18 := by dsimp only [w]; omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨V4,hV4⟩ := odd_window_split V3 [d,3,7,5] (C 3) 2
  have h4 : X 4=V4++[w,6,14,10] := by
    have he := hV4.symm.trans hw3
    change V4++oddTail [d,3,7,5] c3 2=X 4++[4] at he
    have hm : (d+c3)%10=d+c3 := Nat.mod_eq_of_lt (by omega)
    have hm' : d%10=d := Nat.mod_eq_of_lt (by omega)
    have hs : (d+c3)+d=w := by dsimp only [w]; omega
    have hf : oddTail [d,3,7,5] c3 2=[w,6,14,10,4] := by
      have hh := existingRootAlphabetOddThree d c3 hd hc3
      simpa only [hq3,hm,hm',Nat.add_zero,hs] using hh
    rw [hf] at he
    have hh : (V4++[w,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry V4 (C 4)
  have hc4 : c4≤1 := exit_bound V4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro x hx
    apply hW.source_bounded 4 (by decide) x
    rw [h4]
    exact List.mem_append_left [w,6,14,10] hx)
  let L := w%10+6+(w+c4)/10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨V5,hV5⟩ := even_window_split V4 [6,14,10] w (C 4) 0 4 9
  have h5 : X 5=V5++[L,11,6] := by
    have he := hV5.symm.trans hw4
    change V5++evenTail [w,6,14,10] c4 0 4=X 5++[5] at he
    have hf := existingRootAlphabetEvenFour w 0 c4 hw (by decide) hc4
    simp only [Nat.add_zero] at hf
    rw [hf] at he
    have hh : (V5++[L,11,6])++[5]=X 5++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have e5 := existingCorridorMiddleEdge k R hk h 5 (by decide)
  have e6 := existingCorridorMiddleEdge k R hk h 6 (by decide)
  have e7 := existingCorridorMiddleEdge k R hk h 7 (by decide)
  have e8 := existingCorridorMiddleEdge k R hk h 8 (by decide)
  have e9 := existingCorridorMiddleEdge k R hk h 9 (by decide)
  have e10 := existingCorridorMiddleEdge k R hk h 10 (by decide)
  have e11 := existingCorridorMiddleEdge k R hk h 11 (by decide)
  have e12 := existingCorridorMiddleEdge k R hk h 12 (by decide)
  have hs5 : wordAt 0 5++R 5=(V5++[L])++[11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using h5
  obtain ⟨W5,a5,_,_,_,_,_,hW5,ha5,_,_,_,_,_,_⟩ :=
    EightBulkCorridorRefinement.first_crop_corridor_refined 0
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (V5++[L]) hs5 e5 e6 e7 e8 e9 e10 e11 e12
  have hLa : L=a5 := by
    have he : (V5++[L])++[11,6]=(W5++[a5])++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hW5
    have hh := congrArg List.reverse (List.append_cancel_right he)
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append] at hh
    exact (List.cons.inj hh).1
  have hLopts : L=11 ∨ L=16 := by
    rcases ha5 with ⟨ha11,_,_⟩|⟨ha16,_,_⟩
    · exact Or.inl (hLa.trans ha11)
    · exact Or.inr (hLa.trans ha16)
  have hdopts : d=2 ∨ d=4 ∨ d=7 :=
    existingTenAlphabetPhaseThreeOptions d c3 c4 hc3 hc4 hsmall
      (by simpa only [L,w] using hLopts)
  have huopts := existingTenAlphabetRootOptions u c1 c2 d hu hc1 hc2 rfl hdopts
  simpa only [List.mem_cons,List.mem_nil_iff,or_false] using huopts

/-- The ten-root predecessor alphabet is derived from actual first
images and same-row later exits of the unchanged complete return. -/
theorem returning_full_ten_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat)
    (hroot : word 0++R 0=P++[b,9,0,1,10,4]) :
    b∈[10,11,13,15,16,17] := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[b,9,0,1,10,4] at hroot
  have hfive : word 0++R 0=(P++[b])++[9,0,1,10,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hcorr := EightBulkTenFiveCorridor.returning_full_ten_five_corridor
    k R hk h (P++[b]) 9 hfive
  have hb : b≤18 := hW.source_bounded 0 (by decide) b (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left [b,9,0,1,10,4] hz)
  have hgate : (b+c0)/10=1 := by
    simpa only [exit_append,exitCarry,c0,C] using hcorr.root_gate.2
  have hb9 : b≠9 := by
    intro heq
    apply returning_full_not_double_nine_ten k R hk h P
    simpa only [heq] using hroot
  have hb10 : 10≤b := by omega
  let u := b-10
  have hu : u≤8 := by dsimp only [u]; omega
  have hbu : b=10+u := by dsimp only [u]; omega
  have hr : word 0++R 0=P++[10+u,9,0,1,10,4] := by
    simpa only [hbu] using hroot
  obtain ⟨V1,h1⟩ := EightBulkTenOpeningImages.returning_ten_first_single
    k R hk h P u hu hr
  have huopts := phase_one_small_predecessor_options k R hk h V1 u hu h1
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at huopts ⊢
  rcases huopts with hu0|hu1|hu3|hu5|hu6|hu7 <;> omega

/-- The free-cap form retains the complete original bulk in the prefix. -/
theorem returning_cap_ten_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat) (hroot : R 0=P++[b,9,0,1,10,4]) :
    b∈[10,11,13,15,16,17] := by
  apply returning_full_ten_predecessor_options k R hk h (word 0++P) b
  simpa only [hroot,List.append_assoc]

end NeutralNineCap.EightBulkTenRootAlphabet
#print axioms NeutralNineCap.EightBulkTenRootAlphabet.phase_one_small_predecessor_options
#print axioms NeutralNineCap.EightBulkTenRootAlphabet.returning_full_ten_predecessor_options
#print axioms NeutralNineCap.EightBulkTenRootAlphabet.returning_cap_ten_predecessor_options
