import P196.NeutralNineCap.EightBulkFourteenThirteenCarryZero
import P196.NeutralNineCap.EightBulkPhaseThreeOneSmallPredecessors

/-! The actual carry-zero (14,13) branch retains the original predecessor
and its exact first-three-row prefixes. Phase5/7 restrict its inner carry
cases through the phase3 coefficient1. -/
namespace NeutralNineCap.EightBulkFourteenThirteenZeroPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def OriginalOptions (p : Nat) : Prop :=
  (4≤p ∧ p≤8) ∨ (13≤p ∧ p≤18)

def OpeningCases (A c1 E c3 : Nat) : Prop :=
  (A=9 ∧ c1=1 ∧ E=0) ∨
  (A=10 ∧ c1=0 ∧ E=1 ∧ c3=1) ∨
  (A=10 ∧ c1=1 ∧ E=2) ∨
  (A=11 ∧ c1=0 ∧ E=3 ∧ c3=0) ∨
  (A=12 ∧ c1=0 ∧ E=5 ∧ c3=0) ∨
  (A=12 ∧ c1=1 ∧ E=6) ∨
  (A=13 ∧ c1=0 ∧ E=7) ∨
  (A=14 ∧ c1=1 ∧ E=1 ∧ c3=1)

def InnerProfile (X : Nat → List Nat) (C : Nat → Nat)
    (P U1 U2 T Q5 Q7 : List Nat) : Prop :=
  ∃ Q S1 S2 S3 : List Nat, ∃ p A B E : Nat,
    P=Q++[p] ∧ bounded Q ∧ OriginalOptions p ∧
    U1=S1++[A] ∧
    A=4+(p+exitCarry Q 1)/10+(p+1)%10 ∧
    S1=window Q 1 ((p+1)/10) [(p+exitCarry Q 1)%10] [9] [] ∧
    U2=S2++[B] ∧ B=(A+exitCarry S1 0)%10+(A+1)%10 ∧
    S2=aligned S1 0 1 ∧
    T=S3++[E] ∧ E=(B+exitCarry S2 1)/10+B%10 ∧
    S3=window S2 1 (B/10) [(B+exitCarry S2 1)%10] [9] [] ∧
    OpeningCases A (exitCarry S1 0) E (exitCarry S3 0) ∧
    EightBulkPhaseThreeOneSmallPredecessors.PrefixProfile X C S3 Q5 Q7 E

def RootProfile (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ U1 U2 T Q5 Q7 Q8 P9 : List Nat,
    word 1++R 1=U1++[9,10,8,3,6,10,10,6,5] ∧ exitCarry U1 0=1 ∧
    U1=window P 1 1 [4+exitCarry P 1] [9] [] ∧
    word 2++R 2=U2++[0,1,17,6,13,1,1,13,10] ∧ U2=aligned U1 0 1 ∧
    word 3++R 3=T++[1,9,14,10,5,2,5,5] ∧ exitCarry T 0=0 ∧
    T=window U2 1 0 [exitCarry U2 1] [9] [] ∧
    word 5++R 5=Q5++[12,18,10,3,6,5,2] ∧ exitCarry Q5 0=0 ∧
    word 7++R 7=Q7++[14,10,8,10,4,5] ∧ exitCarry Q7 (lowInAt 0 7)=1 ∧
    word 8++R 8=Q8++[10,1,18,0,9,10,10] ∧
    word 9++R 9=P9++[2,10,9,10,0,2] ∧ exitCarry P9 (lowInAt 0 9)=0 ∧
    InnerProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0)
      P U1 U2 T Q5 Q7

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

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

private def second (a c : Nat) : Nat := (a+c)%10+(a+1)%10

private def third (b c : Nat) : Nat := (b+c)/10+b%10

private theorem image1 (a c : Nat) (hone : (a+c)/10=1) :
    oddTail [a,9,10,8,3,6,10,10,6,5] c 5=
      [second a c,0,1,17,6,13,1,1,13,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hone,second]

private theorem second_bound (a c : Nat) : second a c≤18 := by
  have h1 := Nat.mod_lt (a+c) (by decide : 0<10)
  have h2 := Nat.mod_lt (a+1) (by decide : 0<10)
  simp only [second]
  omega

private theorem image2 (b c : Nat) (hb : b≤18) (hc : c≤1) :
    evenTail [b,0,1,17,6,13,1,1,13,10] c 1 0=
      [third b c,1,9,14,10,5,2,5,5,2] := by
  have hq : (b+c)/10≤1 := by omega
  have hdiv : ((b+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmod : ((b+c)/10)%10=(b+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hdiv,hmod,third]

private theorem first_bound (p c : Nat) (hc : c≤1) :
    4+c+(p+1)%10≤14 := by
  have hm := Nat.mod_lt (p+1) (by decide : 0<10)
  omega

private theorem first_lower (A c : Nat) (hc : c≤1) (h : (A+c)/10=1) : 9≤A := by omega

private theorem first_reverse (A : Nat) (hlo : 9≤A) (hhi : A≤14) :
    (A+1)/10=1 := by omega

private theorem original_options (p c : Nat) (hp : p≤18) (hc : c≤1)
    (h : 9≤4+(p+c)/10+(p+1)%10) : OriginalOptions p := by
  by_cases hs : p<9
  · have hd : (p+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (p+1)%10=p+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    exact Or.inl ⟨by omega,by omega⟩
  · by_cases he : p=9
    · subst p
      have hd : (9+c)/10≤1 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at h
      omega
    · have hd : (p+c)/10=1 := by omega
      have hm : (p+1)%10=p-9 := by omega
      rw [hd,hm] at h
      exact Or.inr ⟨by omega,hp⟩

private theorem opening_cases (A c d e : Nat)
    (hA : A≤14) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hone : (A+c)/10=1)
    (ho : EightBulkPhaseThreeOneSmallPredecessors.PrefixOptions
      (third (second A c) d) e) :
    OpeningCases A c (third (second A c) d) e := by
  have hcases : A=9 ∨ A=10 ∨ A=11 ∨ A=12 ∨ A=13 ∨ A=14 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;>
    rcases bit d hd with rfl|rfl <;>
    rcases bit e he with rfl|rfl <;>
    simp_all [second,third,OpeningCases,EightBulkPhaseThreeOneSmallPredecessors.PrefixOptions]

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem original_nonempty (R P : List Nat)
    (h : word 0++R=P++[14,13,6,11,10,5,5,5,1,4]) : P≠[] := by
  intro hp
  have hh := congrArg (fun L : List Nat => L.headD 0) h
  rw [hp] at hh
  change (0:Nat)=14 at hh
  exact (by decide : (0:Nat)≠14) hh

private theorem zero_inner_profile
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (P U1 U2 T Q5 Q7 : List Nat) (l7 : Nat) (hl7 : l7≤1) (hb7 : bounded (X 7))
    (hC1 : C 1=0) (hC2 : C 2=1) (hC3 : C 3=0) (hC5 : C 5=0)
    (hP : bounded P) (hPne : P≠[])
    (hU1 : U1=window P 1 1 [4+exitCarry P 1] [9] [])
    (hrow1 : X 1=U1++[9,10,8,3,6,10,10,6,5]) (hcU1 : exitCarry U1 0=1)
    (hU2 : U2=aligned U1 0 1)
    (hrow2 : X 2=U2++[0,1,17,6,13,1,1,13,10])
    (hT : T=window U2 1 0 [exitCarry U2 1] [9] [])
    (hrow3 : X 3=T++[1,9,14,10,5,2,5,5]) (hcT : exitCarry T 0=0)
    (hrow5 : X 5=Q5++[12,18,10,3,6,5,2]) (hcQ5 : exitCarry Q5 0=0)
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcQ7 : exitCarry Q7 l7=1) :
    InnerProfile X C P U1 U2 T Q5 Q7 := by
  rcases List.eq_nil_or_concat P with hp|⟨Q,p,hPsplit⟩
  · exact False.elim (hPne hp)
  rw [List.concat_eq_append] at hPsplit
  have hQb : bounded Q := by
    intro a ha
    apply hP a
    rw [hPsplit]
    exact List.mem_append_left [p] ha
  have hp : p≤18 := by
    apply hP p
    rw [hPsplit]
    simp
  have hcQ : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQb
  have hcP : exitCarry P 1≤1 := exit_bound P 1 (by decide) hP
  have hPcarry : exitCarry P 1=(p+exitCarry Q 1)/10 := by
    simp only [hPsplit,exit_append,exitCarry]
  let S1 := window Q 1 ((p+1)/10) [(p+exitCarry Q 1)%10] [9] []
  let A := 4+exitCarry P 1+(p+1)%10
  have hU1split : U1=S1++[A] := by
    rw [hU1]
    have hw := padded_window_append Q p 1 (4+exitCarry P 1) 9
    simpa only [S1,A,←hPsplit] using hw
  have hA : A≤14 := first_bound p (exitCarry P 1) hcP
  have hX1 : X 1=S1++[A,9,10,8,3,6,10,10,6,5] := by
    simpa only [hU1split,List.append_assoc,List.cons_append,List.nil_append] using hrow1
  let c1 := exitCarry S1 (C 1)
  have hc1 : c1≤1 := prefix_bound X C J hW 1 (by decide)
    S1 [A,9,10,8,3,6,10,10,6,5] hX1
  have hAcarry : (A+c1)/10=1 := by
    have hh := hcU1
    rw [hU1split,exit_append] at hh
    simpa only [c1,hC1] using hh
  let B := second A c1
  obtain ⟨S2,hs2⟩ := odd_window_split S1 [A,9,10,8,3,6,10,10,6,5] (C 1) 5
  have hX2 : X 2=S2++[B,0,1,17,6,13,1,1,13,10] := by
    have hw := hW.window1
    rw [hX1] at hw
    have hh := hs2.symm.trans hw
    rw [image1 A c1 hAcarry] at hh
    have he : (S2++[B,0,1,17,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hU2split : U2=S2++[B] := by
    have hh : U2++[0,1,17,6,13,1,1,13,10]=(S2++[B])++[0,1,17,6,13,1,1,13,10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow2.symm.trans hX2
    exact List.append_cancel_right hh
  have hB : B≤18 := second_bound A c1
  let c2 := exitCarry S2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C J hW 2 (by decide)
    S2 [B,0,1,17,6,13,1,1,13,10] hX2
  let E := third B c2
  obtain ⟨S3,hs3⟩ := even_window_split S2 [0,1,17,6,13,1,1,13,10] B (C 2) 1 0 (J 2)
  simp only [Nat.zero_add] at hs3
  have hX3 : X 3=S3++[E,1,9,14,10,5,2,5,5] := by
    have hw := hW.window2
    rw [hX2] at hw
    have hh := hs3.symm.trans hw
    rw [image2 B c2 hB hc2] at hh
    have he : (S3++[E,1,9,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hTsplit : T=S3++[E] := by
    have hh : T++[1,9,14,10,5,2,5,5]=(S3++[E])++[1,9,14,10,5,2,5,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow3.symm.trans hX3
    exact List.append_cancel_right hh
  let c3 := exitCarry S3 (C 3)
  have hc3 : c3≤1 := prefix_bound X C J hW 3 (by decide)
    S3 [E,1,9,14,10,5,2,5,5] hX3
  have hcT' : exitCarry (S3++[E]) (C 3)=0 := by
    simpa only [hTsplit,hC3] using hcT
  have hcQ5' : exitCarry Q5 (C 5)=0 := by
    simpa only [hC5] using hcQ5
  have hcore :=
    EightBulkPhaseThreeOneSmallPredecessors.phase3_one_small_predecessor_profile
      X C J hW S3 Q5 Q7 E l7 hl7 hb7 hX3 hcT' hrow5 hcQ5' hrow7 hcQ7
  have hcorecopy := hcore
  obtain ⟨_P4,_P5,_P6,_P7,_f,_g,_h,_i,_h4,_h5,_hq5,_h6,_h7,_hq7,
    _hf,_hg,_hh,_hi,_hgopts,hEopts⟩ := hcorecopy
  have hAcases := opening_cases A c1 c2 c3 hA hc1 hc2 hc3 hAcarry hEopts
  have hA9 : 9≤A := first_lower A c1 hc1 hAcarry
  have hpoptions : OriginalOptions p := original_options p (exitCarry Q 1) hp hcQ
    (by simpa only [A,hPcarry] using hA9)
  have hArev : (A+1)/10=1 := first_reverse A hA9 hA
  have hS2exact : S2=aligned S1 0 1 := by
    have hh : U2=(aligned S1 0 1)++[B] := by
      rw [hU2,hU1split,aligned_append]
      simp [hArev,B,second,c1,hC1,NeutralRunInverse.aligned,digits,exitCarry]
    exact List.append_cancel_right (hU2split.symm.trans hh)
  have hU2carry : exitCarry U2 1=(B+exitCarry S2 1)/10 := by
    simp only [hU2split,exit_append,exitCarry]
  have hS3exact : S3=window S2 1 (B/10) [(B+exitCarry S2 1)%10] [9] [] := by
    have hh : T=(window S2 1 (B/10) [(B+exitCarry S2 1)%10] [9] [])++[E] := by
      rw [hT,hU2carry,hU2split,padded_window_append]
      simp only [Nat.add_zero,E,third,c2,hC2]
    exact List.append_cancel_right (hTsplit.symm.trans hh)
  refine ⟨Q,S1,S2,S3,p,A,B,E,hPsplit,hQb,hpoptions,hU1split,?_,rfl,
    hU2split,?_,hS2exact,hTsplit,?_,hS3exact,?_,hcore⟩
  · exact congrArg (fun c => 4+c+(p+1)%10) hPcarry
  · simp only [B,second,c1,hC1]
  · simp only [E,third,c2,hC2]
  · simpa only [c1,c3,hC1,hC3] using hAcases

theorem returning_full_fourteen_thirteen_zero_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    RootProfile R P := by
  obtain ⟨U1,U2,T,Q5,Q7,Q8,P9,h1,hc1,hU1,h2,hU2,h3,hc3,hT,
    h5,hc5,h7,hc7,h8,h9,hc9⟩ :=
    EightBulkFourteenThirteenCarryZero.returning_full_fourteen_thirteen_carry_zero
      k R hk h P hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hPb : bounded P := fun a ha => hW.source_bounded 0 (by decide) a (by
    rw [hroot]
    exact List.mem_append_left _ ha)
  have hPne : P≠[] := original_nonempty (R 0) P hroot
  have h7edge := actual_edge27 k R hk h 7 (by decide)
  have hb7 : bounded (X 7) := h7edge.1
  have hl7 : lowInAt 0 7≤1 := lowInAt_le 0 7
  have hinner := zero_inner_profile X C (fun _ => 9) hW P U1 U2 T Q5 Q7
    (lowInAt 0 7) hl7 hb7 rfl rfl rfl rfl hPb hPne hU1 h1 hc1
    hU2 h2 hT h3 hc3 h5 hc5 h7 hc7
  exact ⟨U1,U2,T,Q5,Q7,Q8,P9,h1,hc1,hU1,h2,hU2,h3,hc3,hT,h5,hc5,
    h7,hc7,h8,h9,hc9,hinner⟩

theorem returning_cap_fourteen_thirteen_zero_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    RootProfile R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[14,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fourteen_thirteen_zero_predecessors k R hk h (word 0++P) hfull

#print axioms returning_full_fourteen_thirteen_zero_predecessors
#print axioms returning_cap_fourteen_thirteen_zero_predecessors
end NeutralNineCap.EightBulkFourteenThirteenZeroPredecessors
