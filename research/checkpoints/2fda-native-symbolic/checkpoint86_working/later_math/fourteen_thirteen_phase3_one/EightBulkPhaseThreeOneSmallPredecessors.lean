import P196.N228RootSuffixCarry.Root114Windows
import P196.N228RootSuffixObstruction.Bridge

/-! The genuine predecessor before the fixed phase3 coefficient1 is
restricted by the same phase5 zero carry and phase7 one carry. -/
namespace NeutralNineCap.EightBulkPhaseThreeOneSmallPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def PrefixOptions (a c : Nat) : Prop :=
  a=0 ∨ (a=1 ∧ c=1) ∨ a=2 ∨ (a=3 ∧ c=0) ∨ (a=5 ∧ c=0) ∨ a=6 ∨ a=7

def PrefixProfile (X : Nat → List Nat) (C : Nat → Nat)
    (T Q5 Q7 : List Nat) (a : Nat) : Prop :=
  ∃ P4 P5 P6 P7 : List Nat, ∃ f g h i : Nat,
    X 4=P4++[f,3,9,9,1,11,4,10,10] ∧
    X 5=P5++[g,12,18,10,3,6,5,2] ∧ Q5=P5++[g] ∧
    X 6=P6++[h,5,18,1,7,12,10,4] ∧
    X 7=P7++[i,14,10,8,10,4,5] ∧ Q7=P7++[i] ∧
    f=2*a+exitCarry T (C 3) ∧
    g=3+(f+exitCarry P4 (C 4))/10+f%10 ∧
    h=g+exitCarry P5 (C 5)+(g+1)%10 ∧
    i=5+(h+exitCarry P6 (C 6))/10+h%10 ∧
    (g=3 ∨ g=4 ∨ g=6 ∨ g=7 ∨ g=8 ∨ g=9) ∧
    PrefixOptions a (exitCarry T (C 3))

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem zero_bound (a c : Nat) (h : (a+c)/10=0) : a≤9 := by omega

private theorem one_lower (a c : Nat) (hc : c≤1) (h : (a+c)/10=1) : 9≤a := by omega

private theorem image3 (a c : Nat) (hzero : (a+c)/10=0) :
    oddTail [a,1,9,14,10,5,2,5,5] c 2=
      [2*a+c,3,9,9,1,11,4,10,10,4] := by
  have hlt : a+c<10 := by omega
  have ha : a<10 := by omega
  have hmod : (a+c)%10=a+c := Nat.mod_eq_of_lt hlt
  have hmoda : a%10=a := Nat.mod_eq_of_lt ha
  have hs : a+c+a=2*a+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hmod,hmoda,hs]

private theorem image4 (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,3,9,9,1,11,4,10,10] c 0 4=
      [3+(f+c)/10+f%10,12,18,10,3,6,5,2,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hd : (3+(f+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (3+(f+c)/10)%10=3+(f+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem third_lower (f c : Nat) : 3≤3+(f+c)/10+f%10 := by omega

private theorem image5 (g c : Nat) (hzero : (g+c)/10=0) :
    oddTail [g,12,18,10,3,6,5,2] c 5=
      [g+c+(g+1)%10,5,18,1,7,12,10,4,10] := by
  have hlt : g+c<10 := by omega
  have hm : (g+c)%10=g+c := Nat.mod_eq_of_lt hlt
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hzero,hm]

private theorem image6 (h c : Nat) (hh : h≤18) (hc : c≤1) :
    evenTail [h,5,18,1,7,12,10,4] c 1 0=
      [5+(h+c)/10+h%10,14,10,8,10,4,5,5] := by
  have hq : (h+c)/10≤1 := by omega
  have hd : (5+(h+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+(h+c)/10)%10=5+(h+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem bad_middle_bound (c d : Nat) (hc : c≤1) (hd : d≤1) :
    5+(5+c+(5+1)%10+d)/10+(5+c+(5+1)%10)%10≤8 := by
  rcases bit c hc with rfl|rfl <;>
    rcases bit d hd with rfl|rfl <;> decide

private theorem fifth_options (g c d i : Nat) (hg3 : 3≤g) (hg9 : g≤9)
    (hc : c≤1) (hd : d≤1)
    (hi : i=5+(g+c+(g+1)%10+d)/10+(g+c+(g+1)%10)%10)
    (hi9 : 9≤i) : g=3 ∨ g=4 ∨ g=6 ∨ g=7 ∨ g=8 ∨ g=9 := by
  have hne5 : g≠5 := by
    intro h5
    have hh := bad_middle_bound c d hc hd
    have hi' := hi
    rw [h5] at hi'
    rw [←hi'] at hh
    omega
  omega

private theorem predecessor_options (a c d : Nat) (ha : a≤9) (hc : c≤1) (hd : d≤1)
    (hzero : (a+c)/10=0)
    (hg : 3+(2*a+c+d)/10+(2*a+c)%10=3 ∨
      3+(2*a+c+d)/10+(2*a+c)%10=4 ∨
      3+(2*a+c+d)/10+(2*a+c)%10=6 ∨
      3+(2*a+c+d)/10+(2*a+c)%10=7 ∨
      3+(2*a+c+d)/10+(2*a+c)%10=8 ∨
      3+(2*a+c+d)/10+(2*a+c)%10=9) : PrefixOptions a c := by
  have ho : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases ho with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit c hc with rfl|rfl <;>
    rcases bit d hd with rfl|rfl <;> simp_all [PrefixOptions]

theorem phase3_one_small_predecessor_profile
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (T Q5 Q7 : List Nat) (a l7 : Nat) (hl7 : l7≤1) (hb7 : bounded (X 7))
    (hrow3 : X 3=T++[a,1,9,14,10,5,2,5,5])
    (hcarry3 : exitCarry (T++[a]) (C 3)=0)
    (hrow5 : X 5=Q5++[12,18,10,3,6,5,2]) (hcarry5 : exitCarry Q5 (C 5)=0)
    (hrow7 : X 7=Q7++[14,10,8,10,4,5]) (hcarry7 : exitCarry Q7 l7=1) :
    PrefixProfile X C T Q5 Q7 a := by
  let c3 := exitCarry T (C 3)
  have hc3 : c3≤1 := prefix_bound X C J hW 3 (by decide)
    T [a,1,9,14,10,5,2,5,5] hrow3
  have hzero3 : (a+c3)/10=0 := by
    have hh := hcarry3
    rw [exit_append] at hh
    exact hh
  have ha9 := zero_bound a c3 hzero3
  let f := 2*a+c3
  obtain ⟨P4,hw4⟩ := odd_window_split T [a,1,9,14,10,5,2,5,5] (C 3) 2
  have hX4 : X 4=P4++[f,3,9,9,1,11,4,10,10] := by
    have hw := hW.window3
    rw [hrow3] at hw
    have hh := hw4.symm.trans hw
    rw [image3 a c3 hzero3] at hh
    have he : (P4++[f,3,9,9,1,11,4,10,10])++[4]=X 4++[4] := by
      simpa only [f,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hf : f≤18 := hW.source_bounded 4 (by decide) f (by rw [hX4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound X C J hW 4 (by decide)
    P4 [f,3,9,9,1,11,4,10,10] hX4
  let g := 3+(f+c4)/10+f%10
  obtain ⟨P5,hw5⟩ := even_window_split P4 [3,9,9,1,11,4,10,10] f (C 4) 0 4 (J 4)
  have hX5 : X 5=P5++[g,12,18,10,3,6,5,2] := by
    have hw := hW.window4
    rw [hX4] at hw
    have hh := hw5.symm.trans hw
    rw [image4 f c4 hf hc4] at hh
    have he : (P5++[g,12,18,10,3,6,5,2])++[5]=X 5++[5] := by
      simpa only [g,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hQ5 : Q5=P5++[g] := by
    have hh : Q5++[12,18,10,3,6,5,2]=(P5++[g])++[12,18,10,3,6,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow5.symm.trans hX5
    exact List.append_cancel_right hh
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound X C J hW 5 (by decide)
    P5 [g,12,18,10,3,6,5,2] hX5
  have hzero5 : (g+c5)/10=0 := by
    have hh := hcarry5
    rw [hQ5,exit_append] at hh
    exact hh
  have hg9 := zero_bound g c5 hzero5
  have hg3 : 3≤g := third_lower f c4
  let h := g+c5+(g+1)%10
  obtain ⟨P6,hw6⟩ := odd_window_split P5 [g,12,18,10,3,6,5,2] (C 5) 5
  have hX6 : X 6=P6++[h,5,18,1,7,12,10,4] := by
    have hw := hW.window5
    rw [hX5] at hw
    have hh := hw6.symm.trans hw
    rw [image5 g c5 hzero5] at hh
    have he : (P6++[h,5,18,1,7,12,10,4])++[10]=X 6++[10] := by
      simpa only [h,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hh18 : h≤18 := hW.source_bounded 6 (by decide) h (by rw [hX6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound X C J hW 6 (by decide)
    P6 [h,5,18,1,7,12,10,4] hX6
  let i := 5+(h+c6)/10+h%10
  obtain ⟨P7,hw7⟩ := even_window_split P6 [5,18,1,7,12,10,4] h (C 6) 1 0 (J 6)
  simp only [Nat.zero_add] at hw7
  have hX7 : X 7=P7++[i,14,10,8,10,4,5] := by
    have hw := hW.window6
    rw [hX6] at hw
    have hh := hw7.symm.trans hw
    rw [image6 h c6 hh18 hc6] at hh
    have he : (P7++[i,14,10,8,10,4,5])++[5]=X 7++[5] := by
      simpa only [i,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hQ7 : Q7=P7++[i] := by
    have hh : Q7++[14,10,8,10,4,5]=(P7++[i])++[14,10,8,10,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow7.symm.trans hX7
    exact List.append_cancel_right hh
  have hc7 : exitCarry P7 l7≤1 := exit_bound P7 l7 hl7 (fun a ha => hb7 a (by
    rw [hX7]
    exact List.mem_append_left _ ha))
  have hone7 : (i+exitCarry P7 l7)/10=1 := by
    have hh := hcarry7
    rw [hQ7,exit_append] at hh
    exact hh
  have hi9 := one_lower i (exitCarry P7 l7) hc7 hone7
  have hgopts := fifth_options g c5 c6 i hg3 hg9 hc5 hc6 rfl hi9
  have haopts := predecessor_options a c3 c4 ha9 hc3 hc4 hzero3
    (by simpa only [g,f] using hgopts)
  exact ⟨P4,P5,P6,P7,f,g,h,i,hX4,hX5,hQ5,hX6,hX7,hQ7,rfl,rfl,rfl,rfl,hgopts,haopts⟩

#print axioms phase3_one_small_predecessor_profile
end NeutralNineCap.EightBulkPhaseThreeOneSmallPredecessors
