import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_6.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.FourEdges.Core

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
open N228ClosingPrefix844.Finite
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem even_three_formula (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1) :
    prefixFrame closingEven [a,b,d] k =
      [a%10+(5+(a+(b+(d+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(d+k)/10)/10)%10,
       (d+(b+a/10)/10)%10+(b+(d+k)/10)%10] := by
  have h1 : (d+k)/10≤1 := by omega
  have h2 : (b+(d+k)/10)/10≤1 := by omega
  have h3 : (a+(b+(d+k)/10)/10)/10≤1 := by omega
  have ht : (a+(b+(d+k)/10)/10)/10=0 ∨ (a+(b+(d+k)/10)/10)/10=1 := by omega
  rcases ht with hz | hz <;> simp [prefixFrame,closingEven,digits,exitCarry,hz]


private theorem prefix643_initial_choices (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (hp : prefixFrame closingEven [a,b,d] k = [6,4,3]) :
    (a=1 ∨ a=10) ∧ (b=3 ∨ b=12) ∧ (d=9 → b=12) := by
  have hdk := N228ClosingPrefix87.prefix643_preimage a b d k ha hb hd hk hp
  have h1 : (d+k)/10≤1 := by omega
  have h2 : (b+(d+k)/10)/10≤1 := by omega
  rw [even_three_formula a b d k ha hb hd hk] at hp
  simp only [List.cons.injEq] at hp
  have haa : a=1 ∨ a=10 := head_checked
    ⟨a,by omega⟩ ⟨(b+(d+k)/10)/10,by omega⟩ hp.1
  have hbb : b=3 ∨ b=12 := by
    rcases haa with rfl | rfl
    · exact second_checked ⟨0,by decide⟩ ⟨b,by omega⟩
        ⟨(d+k)/10,by omega⟩ hp.2.1
    · exact second_checked ⟨1,by decide⟩ ⟨b,by omega⟩
        ⟨(d+k)/10,by omega⟩ hp.2.1
  refine ⟨haa,hbb,?_⟩
  intro hd9
  subst d
  have hk1 : k=1 := by
    rcases hdk with hzero | ⟨_,hone⟩
    · omega
    · exact hone
  subst k
  rcases hbb with hb3 | hb12
  · subst b
    rcases haa with ha1 | ha10 <;> subst a <;> simp at hp
  · exact hb12

private theorem phase74_prefix643_choices (P T : List Nat)
    (h : Accept closingEven P (6::4::3::T)) :
    ∃ a b d A, P=a::b::d::A ∧
      (a=1 ∨ a=10) ∧ (b=3 ∨ b=12) ∧
      (d=0 ∨ (d=9 ∧ exitCarry A.reverse 1=1)) ∧ (d=9 → b=12) := by
  obtain ⟨a,b,d,A,rfl,hd⟩ :=
    N228ClosingPrefix87.phase74_prefix643_structure P T h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hdb := h.1 d (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := take_window_prefix closingEven [a,b,d] A
  have hw := h.2.2.1
  change frameWindow closingEven ([a,b,d]++A) = []++(6::4::3::T)++[2] at hw
  rw [hw] at hp
  have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) = [6,4,3] := by
    simpa [closingEven] using hp.symm
  obtain ⟨haa,hbb,hdbb⟩ := prefix643_initial_choices a b d _ ha hb hdb hk hp'
  exact ⟨a,b,d,A,rfl,haa,hbb,hd,hdbb⟩

private theorem odd_three_formula (a b c k : Nat) :
    prefixFrame f1 [a,b,c] k =
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem odd_1030_impossible (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hg : (a+(b+(c+k)/10)/10)/10=1)
    (hx : (a+1)%10+(a+(b+(c+k)/10)/10)%10=10)
    (hy : (b+(a+1)/10)%10+(b+(c+k)/10)%10=3)
    (hz : (c+(b+(a+1)/10)/10)%10+(c+k)%10=0) : False := by
  have hck : (c+k)/10≤1 := by omega
  have hbk : (b+(c+k)/10)/10≤1 := by omega
  have ha14 : a=14 := by omega
  subst a
  have hb11 : b=11 := by omega
  have hck0 : (c+k)/10=0 := by omega
  subst b
  omega

/-- The complete actual phase73 edge cannot produce the prefix10,3,0.
The same suffix carry is retained; no finite search or fixed width is used. -/
theorem phase73_no_prefix1030 (P T : List Nat)
    (h : Accept f1 P (10::3::0::T)) : False := by
  have hs : ∃ a b c A, P=a::b::c::A := by
    have hn := accepted_length f1 P (10::3::0::T) (by decide) h
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c A => exact ⟨a,b,c,A,rfl⟩
  obtain ⟨a,b,c,A,rfl⟩ := hs
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hg := ((accept1 (a::b::c::A) (10::3::0::T)).mp h).2.1
  rw [high_cons,high_cons,high_cons] at hg
  have hp := take_window_prefix f1 [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f1 ([a,b,c]++A) =
    f1.targetLeft++(10::3::0::T)++f1.targetRight at hw
  rw [hw] at hp
  have hp' : prefixFrame f1 [a,b,c] (exitCarry A.reverse 0)=[10,3,0] := by
    simpa [f1] using hp.symm
  rw [odd_three_formula] at hp'
  simp only [List.cons.injEq] at hp'
  exact odd_1030_impossible a b c _ ha hb hc hk hg hp'.1 hp'.2.1 hp'.2.2.1

/-- Four actual incoming edges restrict the phase74 source to four necessary
three-cell prefixes. The same intermediate words and all finite tails are retained. -/
theorem literal_closing_prefix86_earlier_source (U V W Z T : List Nat)
    (h72 : Accept N228ClosingPrefix856FourEdges.closing72 U V)
    (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::6::T)) :
    ∃ a b d A, W=a::b::d::A ∧
      (a=1 ∨ a=10) ∧ (b=3 ∨ b=12) ∧ (a=10 → b=12) ∧
      (d=0 ∨ (a=1 ∧ b=12 ∧ d=9 ∧ exitCarry A.reverse 1=1)) := by
  obtain ⟨C,rfl,_,_,_⟩ := phase75_prefix86_structure Z T h75
  obtain ⟨a,b,d,A,rfl,ha,hb,hd,hdb⟩ := phase74_prefix643_choices W C h74
  have hten : a=10 → b=12 := by
    intro ha10
    rcases hb with hb3 | hb12
    · have hd0 : d=0 := by
        rcases hd with hd0 | ⟨hd9,_⟩
        · exact hd0
        · have hb12 := hdb hd9
          omega
      have hbad : Accept f1 V (10::3::0::A) := by
        simpa only [ha10,hb3,hd0] using h73
      exact False.elim (phase73_no_prefix1030 V A hbad)
    · exact hb12
  refine ⟨a,b,d,A,rfl,ha,hb,hten,?_⟩
  rcases hd with hd0 | ⟨hd9,hcarry⟩
  · exact Or.inl hd0
  · have hb12 := hdb hd9
    have ha1 : a=1 := by
      rcases ha with ha1 | ha10
      · exact ha1
      · have hbad : Accept f1 V (10::12::9::A) := by
          simpa only [ha10,hb12,hd9] using h73
        exact False.elim
          (N228ClosingPrefix856FourEdges.literal_72_73_no_prefix10129 U V A h72 hbad)
    exact Or.inr ⟨ha1,hb12,hd9,hcarry⟩

/-- The four actual incoming edges at each independently indexed lap root.
No equality between the three root words, width premise, or mass premise is used. -/
theorem first228_prefix86_earlier_source (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ a b d A, Q ((76*k.val+226)%228)=a::b::d::A ∧
      (a=1 ∨ a=10) ∧ (b=3 ∨ b=12) ∧ (a=10 → b=12) ∧
      (d=0 ∨ (a=1 ∧ b=12 ∧ d=9 ∧ exitCarry A.reverse 1=1)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+224)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=72 := by dsimp [s]; omega
  have hm1 : (s+1)%76=73 := by dsimp [s]; omega
  have hm2 : (s+2)%76=74 := by dsimp [s]; omega
  have hm3 : (s+3)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have hz : (s+4)%228=76*k.val := by dsimp [s]; omega
  have hr2 : (76*k.val+226)%228=s+2 := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have h72 : Accept N228ClosingPrefix856FourEdges.closing72 (Q s) (Q (s+1)) := by
    simpa only [hm0,N228ClosingPrefix856FourEdges.table72,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h73 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,N228ClosingPrefix856FourEdges.table73,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h74 : Accept closingEven (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table74,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h75 : Accept closingOdd (Q (s+3)) (8::6::T) := by
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha3,hz,hroot] using he3
  obtain ⟨a,b,d,A,hA,ha,hb,hten,hd⟩ := literal_closing_prefix86_earlier_source
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75
  refine ⟨a,b,d,A,?_,ha,hb,hten,hd⟩
  rw [hr2]
  exact hA


#print axioms phase73_no_prefix1030
#print axioms literal_closing_prefix86_earlier_source
#print axioms first228_prefix86_earlier_source
end N228ClosingPrefix86
