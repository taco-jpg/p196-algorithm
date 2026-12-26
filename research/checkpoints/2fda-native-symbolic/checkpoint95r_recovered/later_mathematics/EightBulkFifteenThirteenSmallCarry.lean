import P196.NeutralNineCap.EightBulkAlignedZeroClosingCarry
import P196.NeutralNineCap.EightBulkPhaseThreeCarryDigits
import P196.NeutralNineCap.EightBulkClosingSmallPairPredecessors
import P196.NeutralNineCap.EightBulkSixElevenSmallCarryRecurrence
import P196.NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing
import P196.UniformCapGluing.Core

/-! The genuine (15,13) opening/closing pair cannot have incoming carry1.
The proof keeps the actual inner closing image and phase5 prefix carry. -/
namespace NeutralNineCap.EightBulkFifteenThirteenSmallCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_last (U : List Nat) (m : Nat) :
    aligned (U++[m]) 0 0=
      aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem scalar_bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem fifteen_inner (z c T d : Nat)
    (h : EightBulkClosingSmallPairPredecessors.InnerOptions z c T d 15 13) :
    T=7 ∧ d=1 ∧ (z=0 ∨ (z=9 ∧ c=1)) := by
  rcases h with h13|h0|h9|h14
  · exact ⟨h13.2.2.1,by omega,h13.2.2.2.2⟩
  · exact False.elim ((by decide : (13 : Nat)≠18) h0.1)
  · exact False.elim ((by decide : (13 : Nat)≠18) h9.1)
  · exact False.elim ((by decide : (13 : Nat)≠18) h14.1)

private theorem closing_last_bound (z c y : Nat) (hc : c≤1)
    (h : z=0 ∨ (z=9 ∧ c=1)) :
    (z+c)%10+(y+(z+1)/10)%10≤10 := by
  have hm := Nat.mod_lt (y+(z+1)/10) (by decide : 0<10)
  rcases h with hz|⟨hz,hc1⟩
  · rw [hz,Nat.zero_add,Nat.mod_eq_of_lt (show c<10 by omega)]
    omega
  · rw [hz,hc1]
    omega

private theorem closing_small_select (m d p : Nat) (hm : m≤10) (hd : d≤1)
    (hq : (m+d)/10=1) (hp : p=(m+d)%10+m%10) (hp9 : 9≤p) :
    m=9 ∧ d=1 ∧ p=9 := by
  have hm9 : 9≤m := by omega
  have ho : m=9 ∨ m=10 := by omega
  rcases ho with h9|h10
  · have hd1 : d=1 := by omega
    exact ⟨h9,hd1,by rw [h9,hd1] at hp; omega⟩
  · have hm1 : (m+d)%10=d := by omega
    have hm2 : m%10=0 := by omega
    rw [hm1,hm2] at hp
    omega

private theorem last_nine_carry (c : Nat) (hc : c≤1)
    (h : (9+c)/10=1) : c=1 := by omega

private theorem prefix_nonempty (R0 P : List Nat)
    (h : word 0++R0=P++[15,13,6,11,10,5,5,5,1,4]) : P≠[] := by
  intro hp
  have hh := congrArg (fun L : List Nat => L.headD 0) h
  rw [hp] at hh
  change (0 : Nat)=15 at hh
  exact (by decide : (0 : Nat)≠15) hh


private theorem closing_one_split (P W L : List Nat) (J : Nat)
    (hne : P≠[]) (hP : bounded P) (hPone : exitCarry P 1=1)
    (hprof : EightBulkClosingSmallPairPredecessors.PrefixProfile P W L 15 13 J) :
    ∃ N Q : List Nat,
      P=Q++[9] ∧ bounded N ∧ bounded Q ∧
      exitCarry N 0=1 ∧ exitCarry Q 1=1 ∧ aligned N 0 0=[9]++Q := by
  obtain ⟨Z,M,z,w,T,t,_hW,_hL,hMwindow,hlen,hZ,hM,hA,_hwt,hopt⟩ := hprof
  have hselect := fifteen_inner z (exitCarry Z 1) T (exitCarry M 0) hopt
  have hMone : exitCarry M 0=1 := hselect.2.1
  have hA0 : aligned M 0 0=[9]++P := by
    simpa only [hselect.1,Nat.reduceDiv] using hA
  have hcZ : exitCarry Z 1≤1 := exit_bound Z 1 (by decide) hZ
  have hZne : Z≠[] := by
    intro hz
    apply hne
    apply List.length_eq_zero.mp
    have hh := hlen
    rw [hz,List.length_nil] at hh
    exact hh.symm
  rcases List.eq_nil_or_concat Z with hz0|⟨Y,y,hZsplit⟩
  · exact False.elim (hZne hz0)
  · rw [List.concat_eq_append] at hZsplit
    let m := (z+exitCarry Z 1)%10+(y+(z+1)/10)%10
    let N := window Y 1 ((y+(z+1)/10)/10)
      [(y+exitCarry Y 1)%10] [J] []
    have hMsplit : M=N++[m] := by
      calc
        M=window Z 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] := hMwindow
        _=window (Y++[y]) 1 ((z+1)/10) [(z+exitCarry Z 1)%10] [J] [] := by
          rw [hZsplit]
        _=N++[m] := padded_window_append Y y ((z+1)/10) ((z+exitCarry Z 1)%10) J
    have hm : m≤10 := closing_last_bound z (exitCarry Z 1) y hcZ hselect.2.2
    have hNb : bounded N := fun x hx => hM x (by
      rw [hMsplit]
      exact List.mem_append_left [m] hx)
    have hcN : exitCarry N 0≤1 := exit_bound N 0 (by decide) hNb
    have hqM : (m+exitCarry N 0)/10=1 := by
      have hh := hMone
      rw [hMsplit,exit_append] at hh
      exact hh
    rcases List.eq_nil_or_concat P with hp0|⟨Q,p,hPsplit⟩
    · exact False.elim (hne hp0)
    · rw [List.concat_eq_append] at hPsplit
      have hQb : bounded Q := fun x hx => hP x (by
        rw [hPsplit]
        exact List.mem_append_left [p] hx)
      have hcQ : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQb
      have hpq : (p+exitCarry Q 1)/10=1 := by
        have hh := hPone
        rw [hPsplit,exit_append] at hh
        exact hh
      have hp9 : 9≤p := by omega
      have hlast : (m+exitCarry N 0)%10+m%10=p := by
        have hh : aligned N 0 (m/10)++[(m+exitCarry N 0)%10+m%10]=
            ([9]++Q)++[p] := by
          have he := hA0
          rw [hMsplit,aligned_last,hPsplit] at he
          simpa only [List.append_assoc] using he
        exact last_cell_eq (aligned N 0 (m/10)) ([9]++Q)
          ((m+exitCarry N 0)%10+m%10) p hh
      have hs := closing_small_select m (exitCarry N 0) p hm hcN hqM hlast.symm hp9
      have hP9 : P=Q++[9] := by simpa only [hs.2.2] using hPsplit
      have hQone : exitCarry Q 1=1 := last_nine_carry (exitCarry Q 1) hcQ
        (by simpa only [hs.2.2] using hpq)
      have hNA : aligned N 0 0=[9]++Q := by
        have hh := hA0
        rw [hMsplit,aligned_last,hP9] at hh
        have he : aligned N 0 0++[9]=([9]++Q)++[9] := by
          simpa only [hs.1,hs.2.1,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,
            List.append_assoc] using hh
        exact List.append_cancel_right he
      exact ⟨N,Q,hP9,hNb,hQb,hs.2.1,hQone,hNA⟩


private theorem full_nine_fifteen_window (Q : List Nat) (hone : exitCarry Q 1=1) :
    window (Q++[9,15,13,6,11,10,5,5,5,1,4]) 1 1
      [exitCarry (Q++[9,15,13,6,11,10,5,5,5,1,4]) 1] [9] [] =
      window Q 1 1 [0] [9] []++[6,10,10,8,3,6,10,10,6,5,5] := by
  have hx : exitCarry (Q++[9,15,13,6,11,10,5,5,5,1,4]) 1=0 := by
    simp [exit_append,hone,exitCarry]
  have hlo : digits (Q++[9,15,13,6,11,10,5,5,5,1,4]) 1=
      digits Q 1++[0,6,4,7,1,1,6,5,5,1,4] := by
    simp [digits_append,hone,digits]
  have hhi : (digits (Q++[9,15,13,6,11,10,5,5,5,1,4]).reverse 1).reverse=
      (digits Q.reverse 1).reverse++[0,6,3,7,2,0,5,5,5,1,5] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits Q 1++[0]) ([9]++(digits Q.reverse 1).reverse)
    [6,4,7,1,1,6,5,5,1,4,0] [0,6,3,7,2,0,5,5,5,1,5] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits Q 1++[0,6,4,7,1,1,6,5,5,1,4,0])
      ([9]++((digits Q.reverse 1).reverse++[0,6,3,7,2,0,5,5,5,1,5])) =
      window Q 1 1 [0] [9] []++[6,10,10,8,3,6,10,10,6,5,5] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,
    List.append_assoc,List.cons_append,List.nil_append] using hz'

private theorem image1 :
    oddTail [6,10,10,8,3,6,10,10,6,5] 0 5=
      [13,1,1,17,6,13,1,1,13,10,10] := by rfl

private theorem image2 (c : Nat) (hc : c≤1) :
    evenTail [13,1,1,17,6,13,1,1,13,10] c 1 0=
      [5,2,9,14,10,5,2,5,5,2] := by
  rcases scalar_bit c hc with rfl|rfl <;> rfl

private theorem image3 (c : Nat) (hc : c≤1) :
    oddTail [5,2,9,14,10,5,2,5,5] c 2=
      [10+c,5,9,9,1,11,4,10,10,4] := by
  rcases scalar_bit c hc with rfl|rfl <;> rfl

private theorem image4 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [10+c,5,9,9,1,11,4,10,10] d 0 4=
      [6+c,14,18,10,3,6,5,2,5] := by
  rcases scalar_bit c hc with rfl|rfl <;>
    rcases scalar_bit d hd with rfl|rfl <;> rfl

private theorem small_carry_zero (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (6+c+d)/10=0 := Nat.div_eq_of_lt (by omega)

private theorem five_carry_zero (c : Nat) (hc : c≤1) :
    (5+c)/10=0 := Nat.div_eq_of_lt (by omega)


private theorem phase_one_to_three
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (N1 : List Nat)
    (hrow1 : X 1=N1++[6,10,10,8,3,6,10,10,6,5])
    (hcarry1 : exitCarry N1 (C 1)=0) :
    ∃ T : List Nat, X 3=T++[5,2,9,14,10,5,2,5,5] := by
  obtain ⟨P2,hP2⟩ := odd_window_split N1 [6,10,10,8,3,6,10,10,6,5] (C 1) 5
  have hX2 : X 2=P2++[13,1,1,17,6,13,1,1,13,10] := by
    have hw := hW.window1
    rw [hrow1] at hw
    have hh := hP2.symm.trans hw
    rw [hcarry1,image1] at hh
    have he : (P2++[13,1,1,17,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C J hW 2 (by decide) P2
    [13,1,1,17,6,13,1,1,13,10] hX2
  obtain ⟨T,hT⟩ := even_window_split P2 [1,1,17,6,13,1,1,13,10] 13 (C 2) 1 0 (J 2)
  have hX3 : X 3=T++[5,2,9,14,10,5,2,5,5] := by
    have hw := hW.window2
    rw [hX2] at hw
    have hh := hT.symm.trans (by simpa only [Nat.zero_add] using hw)
    change T++evenTail [13,1,1,17,6,13,1,1,13,10] c2 1 0=X 3++[2] at hh
    rw [image2 c2 hc2] at hh
    have he : (T++[5,2,9,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  exact ⟨T,hX3⟩

private theorem phase3_five_two_impossible
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q5 : List Nat)
    (hrow3 : X 3=T++[5,2,9,14,10,5,2,5,5])
    (hrow5 : X 5=Q5++[14,18,10,3,6,5,2])
    (hcarry5 : exitCarry Q5 (C 5)=1) : False := by
  let c3 := exitCarry T (C 3)
  have hc3 : c3≤1 := prefix_bound X C J hW 3 (by decide) T
    [5,2,9,14,10,5,2,5,5] hrow3
  obtain ⟨P4,hP4⟩ := odd_window_split T [5,2,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=P4++[10+c3,5,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hP4.symm.trans hw
    change P4++oddTail [5,2,9,14,10,5,2,5,5] c3 2=X 4++[4] at hh
    rw [image3 c3 hc3] at hh
    have he : (P4++[10+c3,5,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide) P4
    [10+c3,5,9,9,1,11,4,10,10] hX4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [5,9,9,1,11,4,10,10] (10+c3)
    (C 4) 0 4 (J 4)
  have hX5 : X 5=P5++[6+c3,14,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hP5.symm.trans hw
    change P5++evenTail [10+c3,5,9,9,1,11,4,10,10] c4 0 4=X 5++[5] at hh
    rw [image4 c3 c4 hc3 hc4] at hh
    have he : (P5++[6+c3,14,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame : Q5=P5++[6+c3] := by
    have hh : Q5++[14,18,10,3,6,5,2]=(P5++[6+c3])++[14,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans hX5
    exact List.append_cancel_right hh
  have hc5 : exitCarry P5 (C 5)≤1 := prefix_bound X C J hW 5 (by decide) P5
    [6+c3,14,18,10,3,6,5,2] hX5
  have hh := hcarry5
  rw [hsame,exit_append] at hh
  change (6+c3+exitCarry P5 (C 5))/10=1 at hh
  have hz := small_carry_zero c3 (exitCarry P5 (C 5)) hc3 hc5
  exact (by decide : (0 : Nat)≠1) (hz.symm.trans hh)

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he


theorem returning_full_fifteen_thirteen_carry_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    exitCarry P 1=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hPbound : bounded P := fun x hx => hW.source_bounded 0 (by decide) x (by
    change x∈word 0++R 0
    rw [hroot]
    exact List.mem_append_left _ hx)
  have hPc : exitCarry P 1≤1 := exit_bound P 1 (by decide) hPbound
  rcases scalar_bit (exitCarry P 1) hPc with hzero|hone
  · exact hzero
  · apply False.elim
    have hne := prefix_nonempty (R 0) P hroot
    have hroot6 : word 0++R 0=(P++[15,13])++[6,11,10,5,5,5,1,4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
    obtain ⟨W,L,_t,_ht,hWrow,hWone,hLrow,hLzero,hwindow,haligned,hlen⟩ :=
      returning_full_six_eleven_closing k R hk h (P++[15,13]) hroot6
    obtain ⟨hXb,hYb,_,_,_⟩ := existingOddTenActualClosingWindows k R hk h
    have hWb : bounded W := fun x hx => hXb x (by
      rw [hWrow]
      exact List.mem_append_left _ hx)
    have hLb : bounded L := fun x hx => hYb x (by
      rw [hLrow]
      exact List.mem_append_left _ hx)
    have hlen2 : W.length=P.length+2 := by
      simpa only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlen
    have haligned2 : aligned L 0 1=([9]++P)++[15,13] := by
      simpa only [List.append_assoc] using haligned
    have hchoice : EightBulkClosingSmallPairPredecessors.TailChoice 15 13 :=
      Or.inl ⟨rfl,Or.inr rfl⟩
    have hclosing := EightBulkClosingSmallPairPredecessors.closing_small_pair_predecessors
      P W L 15 13 (highA 302) hchoice hWb hLb hlen2
      hWone hLzero hwindow haligned2
    obtain ⟨N,Q,hPsplit,hNb,hQb,hNone,hQone,hNA⟩ :=
      closing_one_split P W L (highA 302) hne hPbound hone hclosing
    let N1 := window Q 1 1 [0] [9] []
    have hX0 : X 0=Q++[9,15,13,6,11,10,5,5,5,1,4] := by
      simpa only [X,hPsplit,List.append_assoc,List.cons_append,List.nil_append] using hroot
    have hX1 : X 1=N1++[6,10,10,8,3,6,10,10,6,5] := by
      have hh := hW.window0
      change window (X 0) 1 1 [exitCarry (X 0) 1] [9] []=X 1++[5] at hh
      rw [hX0,full_nine_fifteen_window Q hQone] at hh
      have he : (N1++[6,10,10,8,3,6,10,10,6,5])++[5]=X 1++[5] := by
        simpa only [N1,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hN1b : bounded N1 := fun x hx => hW.source_bounded 1 (by decide) x (by
      rw [hX1]
      exact List.mem_append_left _ hx)
    have hN1zero : exitCarry N1 0=0 :=
      EightBulkAlignedZeroClosingCarry.aligned_zero_one_window_exit_zero
        N Q 9 9 hNb hNone hNA hQb hQone (by decide) hN1b
    obtain ⟨T,hX3⟩ := phase_one_to_three X C (fun _ => 9) hW N1 hX1 hN1zero
    obtain ⟨P3,P9,_P15,j,h3,_hc3,hj,_h15,_hc15,_hlate,_hcor,hrec⟩ :=
      EightBulkSixElevenSmallCarryRecurrence.returning_full_six_eleven_small_carry_recurrence
        k R hk h (P++[15,13]) hroot6
    have hsteps : ∀ t, 5≤t → t<9 →
        Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
      intro t _ht ht
      simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
        actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 9<27))
    obtain ⟨Q3,Q5,_Q6,_Q7,_Q8,a,hP3,_ha,hQ3carry,h5,hc5,_h6,_h7,_hc7,_h8⟩ :=
      EightBulkPhaseThreeCarryDigits.phase3_carry_digits 0 R P3 P9 j hj hrec hsteps
    have hsame3 : Q3++[a]=(T++[5])++[2] := by
      have hh : (Q3++[a])++[9,14,10,5,2,5,5]=
          ((T++[5])++[2])++[9,14,10,5,2,5,5] := by
        have hs : X 3=(Q3++[a])++[9,14,10,5,2,5,5] := by
          simpa only [X,hP3] using h3
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs.symm.trans hX3
      exact List.append_cancel_right hh
    have ha2 : a=2 := last_cell_eq Q3 (T++[5]) a 2 hsame3
    have hQ3same : Q3=T++[5] := by
      have hh : Q3++[2]=(T++[5])++[2] := by simpa only [ha2] using hsame3
      exact List.append_cancel_right hh
    have hcT : exitCarry T 0≤1 := prefix_bound X C (fun _ => 9) hW 3 (by decide)
      T [5,2,9,14,10,5,2,5,5] hX3
    have hj0 : j=0 := by
      have hh := hQ3carry
      change exitCarry Q3 0=j at hh
      rw [hQ3same,exit_append] at hh
      change (5+exitCarry T 0)/10=j at hh
      exact hh.symm.trans (five_carry_zero (exitCarry T 0) hcT)
    have hrow5 : X 5=Q5++[14,18,10,3,6,5,2] := by
      simpa only [X,ha2,hj0,Nat.reduceMul,Nat.reduceAdd,wordAt_time,cutShift,
        Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5
    have hcarry5 : exitCarry Q5 (C 5)=1 := by
      change exitCarry Q5 0=1
      change exitCarry Q5 0=a/2 at hc5
      simpa only [ha2,Nat.reduceDiv] using hc5
    exact phase3_five_two_impossible X C (fun _ => 9) hW T Q5 hX3 hrow5 hcarry5

theorem returning_cap_fifteen_thirteen_carry_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    exitCarry (word 0++P) 1=0 := by
  have hfull : word 0++R 0=(word 0++P)++[15,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fifteen_thirteen_carry_zero k R hk h (word 0++P) hfull

#print axioms returning_full_fifteen_thirteen_carry_zero
#print axioms returning_cap_fifteen_thirteen_carry_zero
end NeutralNineCap.EightBulkFifteenThirteenSmallCarry
