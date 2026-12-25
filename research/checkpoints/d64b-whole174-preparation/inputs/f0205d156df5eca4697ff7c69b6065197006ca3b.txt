import P196.N228ClosingPrefix17415.FourthThirteen
import P196.N228ClosingPrefix17415.EarlierScalars

namespace N228ClosingPrefix17415
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPrefix174 N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000

def fourteenClosing72 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[8],[],true,true,[1],[9],[],true,true,[],[5]⟩

theorem fourteenTable72 : tableFrame 72 = fourteenClosing72 := rfl
theorem fourteenTable73 : tableFrame 73 = f1 := rfl

private theorem earlier_source_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T : List Nat) (x y z : Nat)
    (gf : Geometry f) (h : Accept f P (x::y::z::T)) :
    ∃ a b c A, P=a::b::c::A := by
  have hn := accepted_length f P (x::y::z::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b P =>
      cases P with
      | nil => simp at hn
      | cons c A => exact ⟨a,b,c,A,rfl⟩

private theorem earlier_prefix_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (a b c x y z : Nat) (A T : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem earlier_formula73 (a b c k : Nat) :
    prefixFrame f1 [a,b,c] k =
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem earlier_formula72 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame fourteenClosing72 [a,b,c] k =
      [(a+1)%10+(8+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hh : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases hh with hh|hh <;> simp [prefixFrame,fourteenClosing72,digits,exitCarry,hh]


private theorem phase72_no_head14_seventeen (P T : List Nat) (z : Nat)
    (h : Accept fourteenClosing72 P (14::17::z::T)) : False := by
  obtain ⟨a,b,c,A,rfl⟩ :=
    earlier_source_three fourteenClosing72 P T 14 17 z (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
  have hp := earlier_prefix_three fourteenClosing72 a b c 14 17 z A T rfl h
  change prefixFrame fourteenClosing72 [a,b,c] (exitCarry A.reverse 1)=[14,17,z] at hp
  rw [earlier_formula72 a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hr : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hs : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have hhead := EarlierFinite.even_head_fourteen a
    ((b+(c+exitCarry A.reverse 1)/10)/10) ha hs hp.1
  have hu := EarlierFinite.even_second_upper a b
    ((c+exitCarry A.reverse 1)/10) hhead hb hr
  omega

private theorem phase72_no_head14_thirteen_small (P T : List Nat) (z : Nat)
    (hz : z=2 ∨ z=6)
    (h : Accept fourteenClosing72 P (14::13::z::T)) : False := by
  obtain ⟨a,b,c,A,rfl⟩ :=
    earlier_source_three fourteenClosing72 P T 14 13 z (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
  have hp := earlier_prefix_three fourteenClosing72 a b c 14 13 z A T rfl h
  change prefixFrame fourteenClosing72 [a,b,c] (exitCarry A.reverse 1)=[14,13,z] at hp
  rw [earlier_formula72 a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hr : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hs : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have hhead := EarlierFinite.even_head_fourteen a
    ((b+(c+exitCarry A.reverse 1)/10)/10) ha hs hp.1
  have hb' := EarlierFinite.even_second_thirteen a b
    ((c+exitCarry A.reverse 1)/10) hhead hb hr hp.2.1
  have hl := EarlierFinite.even_third_lower a b c (exitCarry A.reverse 1) hb' hc hk
  omega

/-- The two actual earlier edges exclude the head10 branch of the existing6812 preimage. -/
theorem literal_72_73_no_174_head_ten (U V T : List Nat) (b c : Nat)
    (hb : b=7 ∨ b=16) (hc : c=5 ∨ c=14)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V (10::b::c::T)) : False := by
  obtain ⟨a,d,e,A,rfl⟩ := earlier_source_three f1 V T 10 b c (by decide) h73
  have ha := h73.1 a (by simp)
  have hd := h73.1 d (by simp)
  have he := h73.1 e (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => h73.1 x (by simp [List.mem_reverse.mp hx]))
  have hr : (e+exitCarry A.reverse 0)/10≤1 := by omega
  have hs : (d+(e+exitCarry A.reverse 0)/10)/10≤1 := by omega
  have hg := ((accept1 (a::d::e::A) (10::b::c::T)).mp h73).2.1
  rw [high_cons,high_cons,high_cons] at hg
  have hp := earlier_prefix_three f1 a d e 10 b c A T rfl h73
  change prefixFrame f1 [a,d,e] (exitCarry A.reverse 0)=[10,b,c] at hp
  rw [earlier_formula73] at hp
  simp only [List.cons.injEq] at hp
  have hcell : EarlierFinite.oddCell 1 1 a
      ((d+(e+exitCarry A.reverse 0)/10)/10) 10 := ⟨hg,hp.1⟩
  obtain ⟨rfl,hs1⟩ := EarlierFinite.odd_head_ten a _ ha hs hcell
  have hcell2 : EarlierFinite.oddCell 1 1 d
      ((e+exitCarry A.reverse 0)/10) b := by
    refine ⟨hs1,?_⟩
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hp.2.1
  rcases EarlierFinite.odd_second_restricted d _ b hd hr hb hcell2 with
    ⟨hd13,hr0⟩ | ⟨hd17,_⟩
  · subst d
    have hcell3 : EarlierFinite.oddCell 1 0 e (exitCarry A.reverse 0) c := by
      refine ⟨hr0,?_⟩
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hp.2.2.1
    have he' := EarlierFinite.odd_third_small e (exitCarry A.reverse 0) c he hk hc hcell3
    exact phase72_no_head14_thirteen_small U A e he' h72
  · subst d
    exact phase72_no_head14_seventeen U A e h72

/-- This retains the actual common phase73/74 word and its original three-cell shape. -/
theorem literal_72_74_prefix6812_head_one (U V P T : List Nat)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V P)
    (h74 : Accept closingEven P (6::8::12::T)) :
    ∃ b c A, P=1::b::c::A ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
  obtain ⟨a,b,c,A,rfl,ha,hb,hc⟩ := phase74_prefix6812_source P T h74
  rcases ha with rfl|rfl
  · exact ⟨b,c,A,rfl,hb,hc⟩
  · exact False.elim (literal_72_73_no_174_head_ten U V A b c hb hc h72 h73)

theorem literal_closing_fourteen_head_one (U V P Z T : List Nat)
    (h72 : Accept fourteenClosing72 U V)
    (h73 : Accept f1 V P)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (17::4::15::14::T)) :
    ∃ b c A, P=1::b::c::A ∧ (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
  obtain ⟨D,rfl,_,_,_⟩ := phase75_prefix17415_cut Z (14::T) h75
  exact literal_72_74_prefix6812_head_one U V P (7::D) h72 h73 h74

/-- Four actual incoming edges at each independent original lap root. -/
theorem first228_fourteen_source_head_one (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[17,4,15,14]++T) :
    ∃ b c A, Q ((76*k.val+226)%228)=1::b::c::A ∧
      (b=7 ∨ b=16) ∧ (c=5 ∨ c=14) := by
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
  have h72 : Accept fourteenClosing72 (Q s) (Q (s+1)) := by
    simpa only [hm0,fourteenTable72,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h73 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,fourteenTable73,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h74 : Accept closingEven (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table74,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h75 : Accept closingOdd (Q (s+3)) (17::4::15::14::T) := by
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha3,hz,hroot] using he3
  obtain ⟨b,c,A,hA,hb,hc⟩ := literal_closing_fourteen_head_one
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75
  refine ⟨b,c,A,?_,hb,hc⟩
  rw [hr2]
  exact hA

#print axioms literal_72_73_no_174_head_ten
#print axioms literal_72_74_prefix6812_head_one
#print axioms literal_closing_fourteen_head_one
#print axioms first228_fourteen_source_head_one
end N228ClosingPrefix17415
