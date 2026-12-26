import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! Continue the same actual small route with incoming phase3 carry1.
Its phase9 predecessor is forced to5. The phase4 boundary9 retains its
actual incoming carry, and every later prefix stays correlated. -/
namespace NeutralNineCap.EightBulkPhaseThreeTwoSmallFivePredecessor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def fifth (a c4 : Nat) : Nat :=
  if a=3 then 12 else if a=4 then 14+c4 else if a=5 then 7 else 9

def sixth (a c4 c5 : Nat) : Nat :=
  if a=3 then 5+c5 else if a=4 then 9+2*c4+c5 else 0

def seventh (z c : Nat) : Nat := (z+c)/10+(z+1)%10
def eighth (z c : Nat) : Nat := (z+c)%10+(z+1)%10
def ninth (a c : Nat) : Nat := 1+(a+c)/10+a%10

def CarryOptions (a c4 c5 c6 c7 : Nat) : Prop :=
  (a=3 ∧ c5=0 ∧ c7=0) ∨
  (a=4 ∧ c4=0 ∧ c5=0 ∧ c6=1 ∧ c7=1) ∨
  (a=6 ∧ c5=1 ∧ c7=1)

def CorrelatedProfile (X : Nat → List Nat) (C : Nat → Nat)
    (Q5 Q7 Q8 P9 : List Nat) (a l7 : Nat) : Prop :=
  ∃ P4 P5 P6 P7 U8 U9 : List Nat,
    X 4=P4++[2*a+1,5,9,9,1,11,4,10,10] ∧
    X 5=P5++[fifth a (exitCarry P4 (C 4)),14,18,10,3,6,5,2] ∧
    Q5=P5++[fifth a (exitCarry P4 (C 4))] ∧
    X 6=P6++[sixth a (exitCarry P4 (C 4)) (exitCarry P5 (C 5)),10,18,1,7,12,10,4] ∧
    Q7=P7++[seventh (sixth a (exitCarry P4 (C 4)) (exitCarry P5 (C 5)))
      (exitCarry P6 (C 6))] ∧
    Q8=U8++[eighth (seventh (sixth a (exitCarry P4 (C 4)) (exitCarry P5 (C 5)))
      (exitCarry P6 (C 6))) (exitCarry P7 l7)] ∧
    P9=U9++[5] ∧
    CarryOptions a (exitCarry P4 (C 4)) (exitCarry P5 (C 5))
      (exitCarry P6 (C 6)) (exitCarry P7 l7)

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega
private theorem small (a : Nat) (hl : 3≤a) (hh : a≤6) :
    a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega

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

private theorem crop_image (P : List Nat) (a l : Nat) :
    aligned (P++[a]) l 1=
      aligned P l ((a+1)/10)++[(a+exitCarry P l)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem image3 (a : Nat) (hl : 3≤a) (hh : a≤6) :
    oddTail [a,2,9,14,10,5,2,5,5] 1 2=
      [2*a+1,5,9,9,1,11,4,10,10,4] := by
  rcases small a hl hh with rfl|rfl|rfl|rfl <;> rfl

private theorem image4 (a c : Nat) (hl : 3≤a) (hh : a≤6) (hc : c≤1) :
    evenTail [2*a+1,5,9,9,1,11,4,10,10] c 0 4=
      [fifth a c,14,18,10,3,6,5,2,5] := by
  rcases small a hl hh with rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> rfl

private theorem image5 (a c4 c5 : Nat) (hl : 3≤a) (hh : a≤6)
    (hc4 : c4≤1) (hc5 : c5≤1) (hq : (fifth a c4+c5)/10=1) :
    oddTail [fifth a c4,14,18,10,3,6,5,2] c5 5=
      [sixth a c4 c5,10,18,1,7,12,10,4,10] := by
  rcases small a hl hh with rfl|rfl|rfl|rfl <;>
    rcases bit c4 hc4 with rfl|rfl <;> rcases bit c5 hc5 with rfl|rfl <;>
    simp_all [fifth,sixth,oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem sixth_options (a c4 c5 : Nat) (hl : 3≤a) (hh : a≤6)
    (hc4 : c4≤1) (hc5 : c5≤1) (hq : (fifth a c4+c5)/10=1) :
    sixth a c4 c5=0 ∨ sixth a c4 c5=5 ∨ sixth a c4 c5=6 ∨
    sixth a c4 c5=9 ∨ sixth a c4 c5=10 ∨ sixth a c4 c5=11 ∨ sixth a c4 c5=12 := by
  rcases small a hl hh with rfl|rfl|rfl|rfl <;>
    rcases bit c4 hc4 with rfl|rfl <;> rcases bit c5 hc5 with rfl|rfl <;>
    simp_all [fifth,sixth]

private theorem image6 (z c : Nat)
    (hz : z=0 ∨ z=5 ∨ z=6 ∨ z=9 ∨ z=10 ∨ z=11 ∨ z=12) (hc : c≤1) :
    evenTail [z,10,18,1,7,12,10,4] c 1 0=
      [seventh z c,10,10,8,10,4,5,5] := by
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> rfl

private theorem seventh_options (z c : Nat)
    (hz : z=0 ∨ z=5 ∨ z=6 ∨ z=9 ∨ z=10 ∨ z=11 ∨ z=12) (hc : c≤1) :
    seventh z c=0 ∨ seventh z c=1 ∨ seventh z c=2 ∨ seventh z c=3 ∨
    seventh z c=4 ∨ seventh z c=6 ∨ seventh z c=7 := by
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> decide

private theorem eighth_options (a c : Nat)
    (ha : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=6 ∨ a=7) (hc : c≤1) :
    eighth a c=1 ∨ eighth a c=2 ∨ eighth a c=3 ∨ eighth a c=4 ∨
    eighth a c=5 ∨ eighth a c=6 ∨ eighth a c=7 ∨ eighth a c=8 ∨
    eighth a c=9 ∨ eighth a c=10 ∨ eighth a c=13 ∨ eighth a c=14 ∨
    eighth a c=15 ∨ eighth a c=16 := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> decide

private theorem image8 (a c : Nat)
    (ha : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨
      a=9 ∨ a=10 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16) (hc : c≤1) :
    evenTail [a,1,1,18,0,9,10,10] c 0 4=
      [ninth a c,2,10,9,10,0,2,5] := by
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;> rfl

private theorem selection (a c4 c5 c6 c7 c8 : Nat)
    (ha3 : 3≤a) (ha6 : a≤6) (hc4 : c4≤1)
    (hc5 : c5≤1) (hc6 : c6≤1) (hc7 : c7≤1) (hc8 : c8≤1)
    (hq5 : (fifth a c4+c5)/10=1)
    (hd : ninth (eighth (seventh (sixth a c4 c5) c6) c7) c8=0 ∨
      ninth (eighth (seventh (sixth a c4 c5) c6) c7) c8=1 ∨
      ninth (eighth (seventh (sixth a c4 c5) c6) c7) c8=5) :
    ninth (eighth (seventh (sixth a c4 c5) c6) c7) c8=5 ∧ CarryOptions a c4 c5 c6 c7 := by
  rcases small a ha3 ha6 with rfl|rfl|rfl|rfl <;>
    rcases bit c4 hc4 with rfl|rfl <;>
    rcases bit c5 hc5 with rfl|rfl <;>
    rcases bit c6 hc6 with rfl|rfl <;>
    rcases bit c7 hc7 with rfl|rfl <;>
    rcases bit c8 hc8 with rfl|rfl <;>
    simp_all [fifth,sixth,seventh,eighth,ninth,CarryOptions]

/-- The same carry1 route has genuine phase9 predecessor5. -/
theorem phase3_two_small_predecessor_five
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q5 Q7 Q8 P9 : List Nat) (a l7 l8 j8 head : Nat)
    (ha3 : 3≤a) (ha6 : a≤6) (hl7 : l7≤1) (hl8 : l8≤1)
    (hb7 : bounded (X 7)) (hb8 : bounded (X 8))
    (h3 : X 3=T++[a,2,9,14,10,5,2,5,5]) (hone : exitCarry T (C 3)=1)
    (h5 : X 5=Q5++[14,18,10,3,6,5,2]) (hc5 : exitCarry Q5 (C 5)=1)
    (h7 : X 7=Q7++[10,10,8,10,4,5])
    (hcrop : aligned Q7 l7 1=[head]++Q8)
    (h8 : X 8=Q8++[1,1,18,0,9,10,10]) (hne8 : Q8≠[])
    (hw8 : window (X 8) l8 0 [4+exitCarry (X 8) l8] [j8] []=X 9++[5])
    (h9 : X 9=P9++[2,10,9,10,0,2])
    (hpred : ∃ U x, P9=U++[x] ∧ (x=0 ∨ x=1 ∨ x=5)) :
    CorrelatedProfile X C Q5 Q7 Q8 P9 a l7 := by
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split T [a,2,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=P4++[2*a+1,5,9,9,1,11,4,10,10] := by
    have hh := hP4.symm.trans hw3
    rw [hone,image3 a ha3 ha6] at hh
    have he : (P4++[2*a+1,5,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [2*a+1,5,9,9,1,11,4,10,10] hX4
  have hw4 := hW.window4
  rw [hX4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [5,9,9,1,11,4,10,10] (2*a+1)
    (C 4) 0 4 (J 4)
  have hX5 : X 5=P5++[fifth a c4,14,18,10,3,6,5,2] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [2*a+1,5,9,9,1,11,4,10,10] c4 0 4=X 5++[5] at hh
    rw [image4 a c4 ha3 ha6 hc4] at hh
    have he : (P5++[fifth a c4,14,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame5 : Q5=P5++[fifth a c4] := by
    have hh : Q5++[14,18,10,3,6,5,2]=(P5++[fifth a c4])++[14,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hX5
    exact List.append_cancel_right hh
  let c5 := exitCarry P5 (C 5)
  have hcP5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    P5 [fifth a c4,14,18,10,3,6,5,2] hX5
  have hq5 : (fifth a c4+c5)/10=1 := by
    have hh := hc5
    rw [hsame5,exit_append] at hh
    exact hh
  let z := sixth a c4 c5
  have hz : z=0 ∨ z=5 ∨ z=6 ∨ z=9 ∨ z=10 ∨ z=11 ∨ z=12 :=
    sixth_options a c4 c5 ha3 ha6 hc4 hcP5 hq5
  have hw5 := hW.window5
  rw [hX5] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [fifth a c4,14,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=P6++[z,10,18,1,7,12,10,4] := by
    have hh := hP6.symm.trans hw5
    change P6++oddTail [fifth a c4,14,18,10,3,6,5,2] c5 5=X 6++[10] at hh
    rw [image5 a c4 c5 ha3 ha6 hc4 hcP5 hq5] at hh
    have he : (P6++[z,10,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [z,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide)
    P6 [z,10,18,1,7,12,10,4] hX6
  let K := seventh z c6
  have hw6 := hW.window6
  rw [hX6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [10,18,1,7,12,10,4] z (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hP7
  have hX7 : X 7=P7++[K,10,10,8,10,4,5] := by
    have hh := hP7.symm.trans hw6
    change P7++evenTail [z,10,18,1,7,12,10,4] c6 1 0=X 7++[5] at hh
    rw [image6 z c6 hz hc6] at hh
    have he : (P7++[K,10,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame7 : Q7=P7++[K] := by
    have hh : Q7++[10,10,8,10,4,5]=(P7++[K])++[10,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h7.symm.trans hX7
    exact List.append_cancel_right hh
  let c7 := exitCarry P7 l7
  have hcP7 : c7≤1 := exit_bound P7 l7 hl7 (fun x hx => by
    apply hb7 x
    rw [hX7]
    exact List.mem_append_left _ hx)
  have hAoptions := eighth_options K c7 (seventh_options z c6 hz hc6) hcP7
  rcases List.eq_nil_or_concat Q8 with hn|⟨U8,A,hQ8⟩
  · exact False.elim (hne8 hn)
  · rw [List.concat_eq_append] at hQ8
    have hlast : eighth K c7=A := by
      have hh := hcrop
      rw [hsame7,crop_image,hQ8] at hh
      have he : aligned P7 l7 ((K+1)/10)++[(K+c7)%10+(K+1)%10]=
          ([head]++U8)++[A] := by
        simpa only [c7,List.append_assoc] using hh
      exact last_cell_eq _ _ _ _ he
    have hA : A=1 ∨ A=2 ∨ A=3 ∨ A=4 ∨ A=5 ∨ A=6 ∨ A=7 ∨ A=8 ∨
        A=9 ∨ A=10 ∨ A=13 ∨ A=14 ∨ A=15 ∨ A=16 := by
      rw [←hlast]
      exact hAoptions
    have hX8 : X 8=U8++[A,1,1,18,0,9,10,10] := by
      simpa only [hQ8,List.append_assoc,List.singleton_append] using h8
    let c8 := exitCarry U8 l8
    have hc8 : c8≤1 := exit_bound U8 l8 hl8 (fun x hx => by
      apply hb8 x
      rw [hX8]
      exact List.mem_append_left _ hx)
    have hw8' := hw8
    rw [hX8] at hw8'
    obtain ⟨U9,hU9⟩ := even_window_split U8 [1,1,18,0,9,10,10] A l8 0 4 j8
    have hX9 : X 9=U9++[ninth A c8,2,10,9,10,0,2] := by
      have hh := hU9.symm.trans hw8'
      change U9++evenTail [A,1,1,18,0,9,10,10] c8 0 4=X 9++[5] at hh
      rw [image8 A c8 hA hc8] at hh
      have he : (U9++[ninth A c8,2,10,9,10,0,2])++[5]=X 9++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame9 : P9=U9++[ninth A c8] := by
      have hh : P9++[2,10,9,10,0,2]=(U9++[ninth A c8])++[2,10,9,10,0,2] := by
        simpa only [List.append_assoc,List.singleton_append] using h9.symm.trans hX9
      exact List.append_cancel_right hh
    obtain ⟨U,x,hP9,hx⟩ := hpred
    have hd : ninth A c8=x := last_cell_eq _ _ _ _ (hsame9.symm.trans hP9)
    have hdvalues : ninth A c8=0 ∨ ninth A c8=1 ∨ ninth A c8=5 := by
      rcases hx with h0|h1|h5
      · exact Or.inl (hd.trans h0)
      · exact Or.inr (Or.inl (hd.trans h1))
      · exact Or.inr (Or.inr (hd.trans h5))
    have hcomputed :
        ninth (eighth (seventh (sixth a c4 c5) c6) c7) c8=0 ∨
        ninth (eighth (seventh (sixth a c4 c5) c6) c7) c8=1 ∨
        ninth (eighth (seventh (sixth a c4 c5) c6) c7) c8=5 := by
      rw [←hlast] at hdvalues
      simpa only [K,z] using hdvalues
    have hs := selection a c4 c5 c6 c7 c8 ha3 ha6 hc4 hcP5 hc6 hcP7 hc8 hq5 hcomputed
    have hD5 : ninth A c8=5 := by
      rw [←hlast]
      exact hs.1
    refine ⟨P4,P5,P6,P7,U8,U9,hX4,hX5,hsame5,hX6,hsame7,?_,?_,hs.2⟩
    · simpa only [hlast] using hQ8
    · simpa only [hD5] using hsame9

#print axioms phase3_two_small_predecessor_five
end NeutralNineCap.EightBulkPhaseThreeTwoSmallFivePredecessor
