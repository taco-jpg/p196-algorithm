import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_6.EarlierStructure
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.SixEdges.Scalars

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem phase73_three_formula (a b c k : Nat) :
    prefixFrame f1 [a,b,c] k =
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem phase73_three_data (P T : List Nat) (x y z : Nat)
    (h : Accept f1 P (x::y::z::T)) :
    ∃ a b c A, P=a::b::c::A ∧ a≤18 ∧ b≤18 ∧ c≤18 ∧
      exitCarry A.reverse 0≤1 ∧
      (a+(b+(c+exitCarry A.reverse 0)/10)/10)/10=1 ∧
      (a+1)%10+(a+(b+(c+exitCarry A.reverse 0)/10)/10)%10=x ∧
      (b+(a+1)/10)%10+(b+(c+exitCarry A.reverse 0)/10)%10=y ∧
      (c+(b+(a+1)/10)/10)%10+(c+exitCarry A.reverse 0)%10=z := by
  have hs : ∃ a b c A, P=a::b::c::A := by
    have hn := accepted_length f1 P (x::y::z::T) (by decide) h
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
    (fun v hv => h.1 v (by simp [List.mem_reverse.mp hv]))
  have hg := ((accept1 (a::b::c::A) (x::y::z::T)).mp h).2.1
  rw [high_cons,high_cons,high_cons] at hg
  have hp := take_window_prefix f1 [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f1 ([a,b,c]++A) =
    f1.targetLeft++(x::y::z::T)++f1.targetRight at hw
  rw [hw] at hp
  have hp' : prefixFrame f1 [a,b,c] (exitCarry A.reverse 0)=[x,y,z] := by
    simpa [f1] using hp.symm
  rw [phase73_three_formula] at hp'
  simp only [List.cons.injEq] at hp'
  exact ⟨a,b,c,A,rfl,ha,hb,hc,hk,hg,hp'.1,hp'.2.1,hp'.2.2.1⟩

private theorem inverse73_130 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hg : (a+(b+(c+k)/10)/10)/10=1)
    (hx : (a+1)%10+(a+(b+(c+k)/10)/10)%10=1)
    (hy : (b+(a+1)/10)%10+(b+(c+k)/10)%10=3)
    (hz : (c+(b+(a+1)/10)/10)%10+(c+k)%10=0) :
    a=10 ∧ b=1 ∧ c=0 ∧ k=0 := by
  have hck : (c+k)/10≤1 := by omega
  have hbk : (b+(c+k)/10)/10≤1 := by omega
  have ha10 : a=10 := by omega
  subst a
  have hbk0 : (b+(c+k)/10)/10=0 := by omega
  have hb1 : b=1 := by omega
  subst b
  have hck0 : (c+k)/10=0 := by omega
  have hc0 : c=0 := by omega
  subst c
  have hk0 : k=0 := by omega
  exact ⟨rfl,rfl,rfl,hk0⟩

private theorem inverse73_1120 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hg : (a+(b+(c+k)/10)/10)/10=1)
    (hx : (a+1)%10+(a+(b+(c+k)/10)/10)%10=1)
    (hy : (b+(a+1)/10)%10+(b+(c+k)/10)%10=12)
    (hz : (c+(b+(a+1)/10)/10)%10+(c+k)%10=0) :
    a=10 ∧ b=5 ∧ c=10 ∧ k=0 := by
  have hck : (c+k)/10≤1 := by omega
  obtain ⟨rfl,rfl⟩ :=
    N228ClosingPrefix856SixEdges.Finite.inverse73_one_twelve
      a b ((c+k)/10) ha hb hck hg hx hy
  have hck1 : (c+k)/10=1 := by omega
  have hc10 : c=10 := by omega
  subst c
  have hk0 : k=0 := by omega
  exact ⟨rfl,rfl,rfl,hk0⟩

private theorem inverse73_10120 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hg : (a+(b+(c+k)/10)/10)/10=1)
    (hx : (a+1)%10+(a+(b+(c+k)/10)/10)%10=10)
    (hy : (b+(a+1)/10)%10+(b+(c+k)/10)%10=12)
    (hz : (c+(b+(a+1)/10)/10)%10+(c+k)%10=0) :
    a=14 ∧ b=15 ∧ c=9 ∧ k=1 := by
  have hck : (c+k)/10≤1 := by omega
  have hbk : (b+(c+k)/10)/10≤1 := by omega
  have ha14 : a=14 := by omega
  subst a
  have hbk1 : (b+(c+k)/10)/10=1 := by omega
  have hb15 : b=15 := by omega
  subst b
  have hck1 : (c+k)/10=1 := by omega
  have hc9 : c=9 := by omega
  subst c
  have hk1 : k=1 := by omega
  exact ⟨rfl,rfl,rfl,hk1⟩

private theorem inverse73_1129 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hg : (a+(b+(c+k)/10)/10)/10=1)
    (hx : (a+1)%10+(a+(b+(c+k)/10)/10)%10=1)
    (hy : (b+(a+1)/10)%10+(b+(c+k)/10)%10=12)
    (hz : (c+(b+(a+1)/10)/10)%10+(c+k)%10=9) :
    a=10 ∧ b=5 ∧ (c=9 ∨ c=14) ∧ k=1 := by
  have hck : (c+k)/10≤1 := by omega
  obtain ⟨rfl,rfl⟩ :=
    N228ClosingPrefix856SixEdges.Finite.inverse73_one_twelve
      a b ((c+k)/10) ha hb hck hg hx hy
  have hck1 : (c+k)/10=1 := by omega
  have hcc : c=9 ∨ c=14 := by omega
  have hk1 : k=1 := by omega
  exact ⟨rfl,rfl,hcc,hk1⟩

/-- The complete actual phase73 edge fixes the prefix and suffix carry. -/
theorem phase73_prefix130_preimage (P T : List Nat)
    (h : Accept f1 P (1::3::0::T)) :
    ∃ A, P=10::1::0::A ∧ exitCarry A.reverse 0=0 := by
  obtain ⟨a,b,c,A,rfl,ha,hb,hc,hk,hg,hx,hy,hz⟩ := phase73_three_data P T 1 3 0 h
  obtain ⟨rfl,rfl,rfl,hcarry⟩ := inverse73_130 a b c _ ha hb hc hk hg hx hy hz
  exact ⟨A,rfl,hcarry⟩

/-- The complete actual phase73 edge fixes the prefix and suffix carry. -/
theorem phase73_prefix1120_preimage (P T : List Nat)
    (h : Accept f1 P (1::12::0::T)) :
    ∃ A, P=10::5::10::A ∧ exitCarry A.reverse 0=0 := by
  obtain ⟨a,b,c,A,rfl,ha,hb,hc,hk,hg,hx,hy,hz⟩ := phase73_three_data P T 1 12 0 h
  obtain ⟨rfl,rfl,rfl,hcarry⟩ := inverse73_1120 a b c _ ha hb hc hk hg hx hy hz
  exact ⟨A,rfl,hcarry⟩

/-- The complete actual phase73 edge fixes the prefix and suffix carry. -/
theorem phase73_prefix10120_preimage (P T : List Nat)
    (h : Accept f1 P (10::12::0::T)) :
    ∃ A, P=14::15::9::A ∧ exitCarry A.reverse 0=1 := by
  obtain ⟨a,b,c,A,rfl,ha,hb,hc,hk,hg,hx,hy,hz⟩ := phase73_three_data P T 10 12 0 h
  obtain ⟨rfl,rfl,rfl,hcarry⟩ := inverse73_10120 a b c _ ha hb hc hk hg hx hy hz
  exact ⟨A,rfl,hcarry⟩

/-- The two possibilities retain the same physical suffix carry. -/
theorem phase73_prefix1129_preimage (P T : List Nat)
    (h : Accept f1 P (1::12::9::T)) :
    ∃ c A, P=10::5::c::A ∧ (c=9 ∨ c=14) ∧ exitCarry A.reverse 0=1 := by
  obtain ⟨a,b,c,A,rfl,ha,hb,hc,hk,hg,hx,hy,hz⟩ := phase73_three_data P T 1 12 9 h
  obtain ⟨rfl,rfl,hcc,hcarry⟩ := inverse73_1129 a b c _ ha hb hc hk hg hx hy hz
  exact ⟨c,A,rfl,hcc,hcarry⟩

/-- The same four incoming edges constrain the actual phase73 source.
Each carry is attached to the suffix of that same source word. -/
theorem literal_closing_prefix86_phase73_source (U V W Z T : List Nat)
    (h72 : Accept N228ClosingPrefix856FourEdges.closing72 U V)
    (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::6::T)) :
    ∃ a b c B, V=a::b::c::B ∧
      ((a=10 ∧ b=1 ∧ c=0 ∧ exitCarry B.reverse 0=0) ∨
       (a=10 ∧ b=5 ∧ c=10 ∧ exitCarry B.reverse 0=0) ∨
       (a=14 ∧ b=15 ∧ c=9 ∧ exitCarry B.reverse 0=1) ∨
       (a=10 ∧ b=5 ∧ (c=9 ∨ c=14) ∧ exitCarry B.reverse 0=1)) := by
  obtain ⟨a,b,d,A,hW,ha,hb,hten,hd⟩ :=
    literal_closing_prefix86_earlier_source U V W Z T h72 h73 h74 h75
  have h73' : Accept f1 V (a::b::d::A) := by
    simpa only [hW] using h73
  rcases hd with hd0 | ⟨ha1,hb12,hd9,hcarryA⟩
  · subst d
    rcases ha with ha1 | ha10
    · subst a
      rcases hb with hb3 | hb12
      · subst b
        obtain ⟨B,hB,hcarry⟩ := phase73_prefix130_preimage V A h73'
        exact ⟨10,1,0,B,hB,Or.inl ⟨rfl,rfl,rfl,hcarry⟩⟩
      · subst b
        obtain ⟨B,hB,hcarry⟩ := phase73_prefix1120_preimage V A h73'
        exact ⟨10,5,10,B,hB,Or.inr (Or.inl ⟨rfl,rfl,rfl,hcarry⟩)⟩
    · have hb12 : b=12 := hten ha10
      subst a
      subst b
      obtain ⟨B,hB,hcarry⟩ := phase73_prefix10120_preimage V A h73'
      exact ⟨14,15,9,B,hB,Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,hcarry⟩))⟩
  · have h731129 : Accept f1 V (1::12::9::A) := by
      simpa only [ha1,hb12,hd9] using h73'
    obtain ⟨c,B,hB,hcc,hcarry⟩ := phase73_prefix1129_preimage V A h731129
    exact ⟨10,5,c,B,hB,Or.inr (Or.inr (Or.inr ⟨rfl,rfl,hcc,hcarry⟩))⟩

/-- The independently indexed lap roots retain the same Q and actual source. -/
theorem first228_prefix86_phase73_source (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ a b c B, Q ((76*k.val+225)%228)=a::b::c::B ∧
      ((a=10 ∧ b=1 ∧ c=0 ∧ exitCarry B.reverse 0=0) ∨
       (a=10 ∧ b=5 ∧ c=10 ∧ exitCarry B.reverse 0=0) ∨
       (a=14 ∧ b=15 ∧ c=9 ∧ exitCarry B.reverse 0=1) ∨
       (a=10 ∧ b=5 ∧ (c=9 ∨ c=14) ∧ exitCarry B.reverse 0=1)) := by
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
  have hr1 : (76*k.val+225)%228=s+1 := by dsimp [s]; omega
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
  obtain ⟨a,b,c,B,hB,hcases⟩ := literal_closing_prefix86_phase73_source
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75
  refine ⟨a,b,c,B,?_,hcases⟩
  rw [hr1]
  exact hB

#print axioms phase73_prefix130_preimage
#print axioms phase73_prefix1120_preimage
#print axioms phase73_prefix10120_preimage
#print axioms phase73_prefix1129_preimage
#print axioms literal_closing_prefix86_phase73_source
#print axioms first228_prefix86_phase73_source
end N228ClosingPrefix86
