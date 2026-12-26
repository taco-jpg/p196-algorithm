import P196.NeutralNineCap.EightBulkPhaseNineThirteenSixReset

/-! The actual prefix immediately before13,6 is restricted by the
same later two-five reset. All intervening prefixes are physical. -/
namespace NeutralNineCap.EightBulkPhaseNineBeforeThirteenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

def PredecessorOptions (a c : Nat) : Prop :=
  (a=9 ∧ c=1) ∨ a=10 ∨ (a=14 ∧ c=1)

private def f (a c : Nat) : Nat := (a+c)%10+(a+1)%10
private def b (a c : Nat) : Nat := (a+c)/10
private def g (a c d : Nat) : Nat := 6+b a c+(f a c+d)/10+f a c%10

private theorem choices (a : Nat) (hlo : 6≤a) (hhi : a≤14) :
    a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 := by omega

private theorem image9 (a c : Nat) (hlo : 6≤a) (hhi : a≤14) (hc : c≤1) :
    oddTail [a,13,6,1,2,10,9,10,0,2] c 5=
      [f a c,6+b a c,13,2,5,1,0,1,1,4,10] := by
  rcases choices a hlo hhi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;> rfl

private theorem image10 (a c d : Nat) (hlo : 6≤a) (hhi : a≤14)
    (hc : c≤1) (hd : d≤1) :
    evenTail [f a c,6+b a c,13,2,5,1,0,1,1,4] d 1 0=
      [g a c d,10+b a c,6,7,6,1,1,2,5,5] := by
  rcases choices a hlo hhi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;> rfl

private theorem select (a c d e : Nat) (hlo : 6≤a) (hhi : a≤14)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hzero : (g a c d+e)/10=0) :
    b a c=1 ∧ PredecessorOptions a c := by
  rcases choices a hlo hhi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases bit_options c hc with rfl|rfl <;>
    rcases bit_options d hd with rfl|rfl <;>
    simp_all [g,f,b,PredecessorOptions] <;> omega

theorem phase9_before_thirteen_predecessors
    (r : Nat) (R : Nat → List Nat) (P Q21 : List Nat) (a : Nat)
    (hlo : 6≤a) (hhi : a≤14)
    (hrow9 : wordAt r 9++R 9=P++[a,13,6,1,2,10,9,10,0,2])
    (hrow21 : wordAt r 21++R 21=Q21++[2,5])
    (hzero21 : exitCarry Q21 (lowInAt r 21)=0)
    (hsteps : ∀ t, 9≤t → t<27 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    PredecessorOptions a (exitCarry P (lowInAt r 9)) ∧
      exitCarry (P++[a]) (lowInAt r 9)=1 := by
  have hbase9 : wordAt r 9++R 9=(P++[a])++[13,6,1,2,10,9,10,0,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hrow9
  obtain ⟨_,Q11,_,hbase11,hreset⟩ :=
    EightBulkPhaseNineThirteenSixReset.phase9_thirteen_six_reset
      r R (P++[a]) Q21 hbase9 hrow21 hzero21 hsteps
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h9' : Accept (rightFrameAtCut r 9) (P++[a,13,6,1,2,10,9,10,0,2]) (wordAt r 10++R 10) := by
    rw [←hrow9]
    exact h9
  let c9 := exitCarry P (lowInAt r 9)
  have hc9 : c9≤1 := prefix_bound r 9 P [a,13,6,1,2,10,9,10,0,2] (wordAt r 10++R 10) h9'
  have hcarry : exitCarry (P++[a]) (lowInAt r 9)=b a c9 := by
    simp only [exit_append,exitCarry,b,c9]
  have hw9 := existingCorridorAdvanceWindow9 r
    (P++[a,13,6,1,2,10,9,10,0,2]) (wordAt r 10++R 10) h9'
  obtain ⟨P10,hs9⟩ := odd_window_split P [a,13,6,1,2,10,9,10,0,2] (lowInAt r 9) 5
  have hrow10 : wordAt r 10++R 10=P10++[f a c9,6+b a c9,13,2,5,1,0,1,1,4] := by
    have hh := hs9.symm.trans hw9
    change P10++oddTail [a,13,6,1,2,10,9,10,0,2] c9 5=(wordAt r 10++R 10)++[10] at hh
    rw [image9 a c9 hlo hhi hc9] at hh
    have he : (P10++[f a c9,6+b a c9,13,2,5,1,0,1,1,4])++[10]=(wordAt r 10++R 10)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h10' : Accept (rightFrameAtCut r 10)
      (P10++[f a c9,6+b a c9,13,2,5,1,0,1,1,4]) (wordAt r 11++R 11) := by
    rw [←hrow10]
    exact h10
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound r 10 P10
    [f a c9,6+b a c9,13,2,5,1,0,1,1,4] (wordAt r 11++R 11) h10'
  have hw10 := existingCorridorMiddleWindow10 r
    (P10++[f a c9,6+b a c9,13,2,5,1,0,1,1,4]) (wordAt r 11++R 11) h10'
  obtain ⟨P11,hs10⟩ := even_window_split P10 [6+b a c9,13,2,5,1,0,1,1,4]
    (f a c9) (lowInAt r 10) 1 0 (highAAt r 10)
  have hrow11 : wordAt r 11++R 11=P11++[g a c9 c10,10+b a c9,6,7,6,1,1,2,5] := by
    have hh := hs10.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [f a c9,6+b a c9,13,2,5,1,0,1,1,4] c10 1 0=
      (wordAt r 11++R 11)++[5] at hh
    rw [image10 a c9 c10 hlo hhi hc9 hc10] at hh
    have he : (P11++[g a c9 c10,10+b a c9,6,7,6,1,1,2,5])++[5]=(wordAt r 11++R 11)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have h11' : Accept (rightFrameAtCut r 11)
      (P11++[g a c9 c10,10+b a c9,6,7,6,1,1,2,5]) (wordAt r 12++R 12) := by
    rw [←hrow11]
    exact h11
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound r 11 P11
    [g a c9 c10,10+b a c9,6,7,6,1,1,2,5] (wordAt r 12++R 12) h11'
  have hQ11 : Q11=P11++[g a c9 c10] := by
    rw [hcarry] at hbase11
    have hh : Q11++[10+b a c9,6,7,6,1,1,2,5]=
        (P11++[g a c9 c10])++[10+b a c9,6,7,6,1,1,2,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hbase11.symm.trans hrow11
    exact List.append_cancel_right hh
  have hz : (g a c9 c10+c11)/10=0 := by
    simpa only [hQ11,exit_append,exitCarry,c11] using hreset
  have hs := select a c9 c10 c11 hlo hhi hc9 hc10 hc11 hz
  exact ⟨hs.2,hcarry.trans hs.1⟩

#print axioms phase9_before_thirteen_predecessors
end NeutralNineCap.EightBulkPhaseNineBeforeThirteenPredecessors
