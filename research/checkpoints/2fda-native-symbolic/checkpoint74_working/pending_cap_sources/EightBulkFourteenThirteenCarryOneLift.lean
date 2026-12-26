import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge
import P196.NeutralNineCap.EightBulkClosingPrefix

/-! A carry1 in the actual third-row prefix of the (14,13) opening
forces an original predecessor18 and retains three exact inner windows. -/
namespace NeutralNineCap.EightBulkFourteenThirteenCarryOneLift
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def InnerProfile (P U1 U2 T : List Nat) : Prop :=
  ∃ Q S1 S2 S3 : List Nat,
    P=Q++[18] ∧ bounded Q ∧ exitCarry P 1=1 ∧
    U1=S1++[14] ∧ exitCarry S1 0=0 ∧
    S1=window Q 1 1 [8+exitCarry Q 1] [9] [] ∧
    U2=S2++[9] ∧ S2=aligned S1 0 1 ∧ exitCarry S2 1=1 ∧
    T=S3++[10] ∧
    S3=window S2 1 0 [0] [9] [] ∧ exitCarry S3 0=0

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

private theorem fourteen_select (a c d e : Nat)
    (ha : a≤14) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h1 : (a+c)/10=1)
    (h3 : (third (second a c) d+e)/10=1) :
    a=14 ∧ c=0 ∧ second a c=9 := by
  have ho : a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 := by omega
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;>
    rcases bit d hd with rfl|rfl <;>
    rcases bit e he with rfl|rfl <;>
    simp_all [second,third]

private theorem nine_third (c : Nat) (hc : c≤1) : third 9 c=9+c := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem nine_carry (c : Nat) (hc : c≤1) (h : (9+c)/10=1) : c=1 := by omega

private theorem image3 :
    oddTail [9,1,9,14,10,5,2,5,5] 1 2=
      [9,4,9,9,1,11,4,10,10,4] := by rfl

private theorem image4 (c : Nat) (hc : c≤1) :
    evenTail [9,4,9,9,1,11,4,10,10] c 0 4=
      [13+c,13,18,10,3,6,5,2,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem high_exit (c d : Nat) (hc : c≤1) (hd : d≤1) :
    (13+c+d)/10=1 := by omega

private theorem predecessor_eighteen (p c : Nat) (hp : p≤18) (hc : c≤1)
    (h : 4+(p+c)/10+(p+1)%10=14) : p=18 := by
  by_cases hs : p<9
  · have hd : (p+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (p+1)%10=p+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    omega
  · by_cases he : p=9
    · subst p
      have hd : (9+c)/10≤1 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at h
      omega
    · have hd : (p+c)/10=1 := by omega
      have hm : (p+1)%10=p-9 := by omega
      rw [hd,hm] at h
      omega

private theorem eighteen_quotient (c : Nat) (hc : c≤1) : (18+c)/10=1 := by omega
private theorem eighteen_remainder (c : Nat) (hc : c≤1) : (18+c)%10=8+c := by omega

private theorem aligned_fourteen (S : List Nat) (hc : exitCarry S 0=0) :
    aligned (S++[14]) 0 1=aligned S 0 1++[9] := by
  rw [aligned_append]
  simp [hc,NeutralRunInverse.aligned,digits,exitCarry]


/-- The lift keeps the actual first-three-row prefixes and their true
reverse inlets. It only applies to the retained phase3 carry1 branch. -/
theorem fourteen_thirteen_carry_one_lift
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (P U1 U2 T Q5 : List Nat)
    (hC1 : C 1=0) (hC2 : C 2=1) (hC3 : C 3=0) (hC5 : C 5=0)
    (hP : bounded P) (hPne : P≠[])
    (hU1 : U1=window P 1 1 [4+exitCarry P 1] [9] [])
    (hrow1 : X 1=U1++[9,10,8,3,6,10,10,6,5]) (hcU1 : exitCarry U1 0=1)
    (hU2 : U2=aligned U1 0 1)
    (hrow2 : X 2=U2++[0,1,17,6,13,1,1,13,10])
    (hT : T=window U2 1 0 [exitCarry U2 1] [9] [])
    (hrow3 : X 3=T++[1,9,14,10,5,2,5,5]) (hcT : exitCarry T 0=1)
    (hrow5 : X 5=Q5++[13,18,10,3,6,5,2]) (hcQ5 : exitCarry Q5 0=0) :
    InnerProfile P U1 U2 T := by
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
  have hA : A≤14 := by
    have hm := Nat.mod_lt (p+1) (by decide : 0<10)
    dsimp only [A]
    omega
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
  have hEcarry : (E+c3)/10=1 := by
    have hh := hcT
    rw [hTsplit,exit_append] at hh
    simpa only [c3,hC3] using hh
  have hselect := fourteen_select A c1 c2 c3 hA hc1 hc2 hc3 hAcarry hEcarry
  have hA14 : A=14 := hselect.1
  have hc1zero : c1=0 := hselect.2.1
  have hB9 : B=9 := hselect.2.2
  have hEform : E=9+c2 := by
    change third B c2=9+c2
    rw [hB9]
    exact nine_third c2 hc2
  have hc2one : c2=1 := by
    rcases bit c2 hc2 with hc20|hc21
    · have hE9 : E=9 := by simp only [hEform,hc20,Nat.add_zero]
      have hc31 : c3=1 := nine_carry c3 hc3 (by simpa only [hE9] using hEcarry)
      have hrow3nine : X 3=S3++[9,1,9,14,10,5,2,5,5] := by
        simpa only [hE9] using hX3
      obtain ⟨S4,hs4⟩ := odd_window_split S3 [9,1,9,14,10,5,2,5,5] (C 3) 2
      have hX4 : X 4=S4++[9,4,9,9,1,11,4,10,10] := by
        have hw := hW.window3
        rw [hrow3nine] at hw
        have hh := hs4.symm.trans hw
        change S4++oddTail [9,1,9,14,10,5,2,5,5] c3 2=X 4++[4] at hh
        rw [hc31,image3] at hh
        have he : (S4++[9,4,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      let c4 := exitCarry S4 (C 4)
      have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
        S4 [9,4,9,9,1,11,4,10,10] hX4
      obtain ⟨S5,hs5⟩ := even_window_split S4 [4,9,9,1,11,4,10,10] 9 (C 4) 0 4 (J 4)
      have hX5 : X 5=S5++[13+c4,13,18,10,3,6,5,2] := by
        have hw := hW.window4
        rw [hX4] at hw
        have hh := hs5.symm.trans hw
        rw [image4 c4 hc4] at hh
        have he : (S5++[13+c4,13,18,10,3,6,5,2])++[5]=X 5++[5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact (List.append_cancel_right he).symm
      have hQ5 : Q5=S5++[13+c4] := by
        have hh : Q5++[13,18,10,3,6,5,2]=(S5++[13+c4])++[13,18,10,3,6,5,2] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans hX5
        exact List.append_cancel_right hh
      have hc5 : exitCarry S5 (C 5)≤1 := prefix_bound X C J hW 5 (by decide)
        S5 [13+c4,13,18,10,3,6,5,2] hX5
      have hbad : exitCarry Q5 0=1 := by
        rw [hQ5,exit_append]
        exact high_exit c4 (exitCarry S5 0) hc4 (by simpa only [hC5] using hc5)
      exact False.elim ((by decide : (0:Nat)≠1) (hcQ5.symm.trans hbad))
    · exact hc21
  have hE10 : E=10 := by simp only [hEform,hc2one,Nat.reduceAdd]
  have hp18 : p=18 := predecessor_eighteen p (exitCarry Q 1) hp hcQ
    (by simpa only [A,hPcarry] using hA14)
  have hPone : exitCarry P 1=1 := by
    rw [hPcarry,hp18]
    exact eighteen_quotient (exitCarry Q 1) hcQ
  have hS1zero : exitCarry S1 0=0 := by
    simpa only [c1,hC1] using hc1zero
  have hS2one : exitCarry S2 1=1 := by
    simpa only [c2,hC2] using hc2one
  have hS1exact : S1=window Q 1 1 [8+exitCarry Q 1] [9] [] := by
    dsimp only [S1]
    simp only [hp18,eighteen_remainder (exitCarry Q 1) hcQ,Nat.reduceAdd,Nat.reduceDiv]
  have hU1fourteen : U1=S1++[14] := by simpa only [hA14] using hU1split
  have hU2nine : U2=S2++[9] := by simpa only [hB9] using hU2split
  have hS2exact : S2=aligned S1 0 1 := by
    have hh : S2++[9]=(aligned S1 0 1)++[9] := by
      calc
        S2++[9]=U2 := hU2nine.symm
        _=aligned U1 0 1 := hU2
        _=aligned S1 0 1++[9] := by
          rw [hU1fourteen]
          exact aligned_fourteen S1 hS1zero
    exact List.append_cancel_right hh
  have hTten : T=S3++[10] := by simpa only [hE10] using hTsplit
  have hU2one : exitCarry U2 1=1 := by
    rw [hU2nine,exit_append]
    simp [hS2one,exitCarry]
  have hS3exact : S3=window S2 1 0 [0] [9] [] := by
    have hw : T=window S2 1 0 [0] [9] []++[10] := by
      rw [hT,hU2one,hU2nine,padded_window_append]
      simp [hS2one]
    exact List.append_cancel_right (hTten.symm.trans hw)
  have hS2b : bounded S2 := by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [hX2]
    exact List.mem_append_left _ ha
  have hS3b : bounded S3 := by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [hX3]
    exact List.mem_append_left _ ha
  have hS3zero : exitCarry S3 0=0 := by
    rw [hS3exact]
    exact EightBulkClosingPrefix.one_prefix_zero_window_exit_zero S2 9 hS2b hS2one
      (by decide) (by rw [←hS3exact]; exact hS3b)
  exact ⟨Q,S1,S2,S3,by simpa only [hp18] using hPsplit,hQb,hPone,
    hU1fourteen,hS1zero,hS1exact,hU2nine,hS2exact,hS2one,hTten,hS3exact,hS3zero⟩

#print axioms fourteen_thirteen_carry_one_lift
end NeutralNineCap.EightBulkFourteenThirteenCarryOneLift
