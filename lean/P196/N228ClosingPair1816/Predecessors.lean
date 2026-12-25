import P196.N228ClosingPair1814.First228

namespace N228ClosingPair1816
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N228ClosingPair1814 N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000

private theorem source_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (P T : List Nat) (x y z : Nat)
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

private theorem prefix_three (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (a b c x y z : Nat) (A T : List Nat)
    (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula74 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closingEven [a,b,c] k =
      [a%10+(5+(a+(b+(c+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hh : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases hh with hh|hh <;> simp [prefixFrame,closingEven,digits,exitCarry,hh]

private theorem formula73 (a b c k : Nat) :
    prefixFrame f1 [a,b,c] k =
      [(a+1)%10+(a+(b+(c+k)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+k)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

private theorem formula72 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing72 [a,b,c] k =
      [(a+1)%10+(8+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have he : (c+k)/10≤1 := by omega
  have hg : (b+(c+k)/10)/10≤1 := by omega
  have hh : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases hh with hh|hh <;> simp [prefixFrame,closing72,digits,exitCarry,hh]

private theorem inverse74_head (a p : Nat)
    (ha : a≤18) (hp : p≤1)
    (h0 : a%10+(5+(a+p)/10)=6) : a=1 ∨ a=10 := by
  have haq : a/10=0 ∨ a/10=1 := by omega
  have hapq : (a+p)/10=0 ∨ (a+p)/10=1 := by omega
  have hid : a%10+10*(a/10)=a := Nat.mod_add_div a 10
  rcases haq with haq|haq <;> rcases hapq with hapq|hapq
  all_goals
    simp only [haq,hapq,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hid h0
    omega

private theorem inverse72_head (a p : Nat)
    (ha : a≤18) (hp : p≤1)
    (h0 : (a+1)%10+(8+(a+p)/10)=10) : a=1 ∨ a=10 := by
  have haq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hapq : (a+p)/10=0 ∨ (a+p)/10=1 := by omega
  have hid : (a+1)%10+10*((a+1)/10)=a+1 := Nat.mod_add_div (a+1) 10
  rcases haq with haq|haq <;> rcases hapq with hapq|hapq
  all_goals
    simp only [haq,hapq,Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hid h0
    omega

private theorem inverse74_698 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : a%10+(5+(a+(b+(c+k)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(c+k)/10)/10)%10=9)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=8) :
    (a=1 ∨ a=10) ∧
      ((b=8 ∧ c=0) ∨ (b=17 ∧ c=0) ∨ (b=17 ∧ c=9)) := by
  have he : (c+k)/10≤1 := by omega
  have hp : (b+(c+k)/10)/10≤1 := by omega
  have hecases : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hpcases : (b+(c+k)/10)/10=0 ∨
      (b+(c+k)/10)/10=1 := by omega
  have ah : a=1 ∨ a=10 :=
    inverse74_head a ((b+(c+k)/10)/10) ha hp h0
  refine ⟨ah,?_⟩
  rcases ah with rfl|rfl
  all_goals rcases hecases with heq|heq
  all_goals rcases hpcases with hpq|hpq
  all_goals
    have hpq' := hpq
    simp only [heq,Nat.add_zero] at hpq'
    simp only [heq,hpq',Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] at h0 h1 h2
    omega

private theorem inverse73_zero (a b c k x y : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hx : x=1 ∨ x=10) (hy : y=8 ∨ y=17)
    (hg : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=x)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=y)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=0) :
    (x=1 ∧ y=8 ∧ a=10 ∧ b=3 ∧ c=10) ∨
    (x=1 ∧ y=17 ∧ a=10 ∧ b=8 ∧ c=0) ∨
    (x=10 ∧ y=8 ∧ a=14 ∧ b=13 ∧ c=9) := by
  have he : (c+k)/10≤1 := by omega
  have hp : (b+(c+k)/10)/10≤1 := by omega
  have hecases : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hpcases : (b+(c+k)/10)/10=0 ∨
      (b+(c+k)/10)/10=1 := by omega
  have ah : a=10 ∨ a=14 := by
    rcases hx with hx|hx <;> rcases hpcases with hpq|hpq
    all_goals rw [hpq] at hg h0
    all_goals omega
  rcases ah with rfl|rfl
  all_goals rcases hy with rfl|rfl
  all_goals rcases hecases with heq|heq
  all_goals rcases hpcases with hpq|hpq
  all_goals
    have hpq' := hpq
    simp only [heq,Nat.add_zero] at hpq'
    simp only [heq,hpq',Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] at hg h0 h1 h2
    omega

private theorem impossible72_1080 (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(8+(a+(b+(c+k)/10)/10)/10)=10)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=8)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=0) : False := by
  have he : (c+k)/10≤1 := by omega
  have hp : (b+(c+k)/10)/10≤1 := by omega
  have hecases : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hpcases : (b+(c+k)/10)/10=0 ∨
      (b+(c+k)/10)/10=1 := by omega
  have ah : a=1 ∨ a=10 :=
    inverse72_head a ((b+(c+k)/10)/10) ha hp h0
  rcases ah with rfl|rfl
  all_goals rcases hecases with heq|heq
  all_goals rcases hpcases with hpq|hpq
  all_goals
    have hpq' := hpq
    simp only [heq,Nat.add_zero] at hpq'
    simp only [heq,hpq',Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] at h0 h1 h2
    omega

/-- The actual moving border fixes the predecessor, its remaining reverse
carry, and the complete returned tail including its final border cell. -/
theorem preimage75_pair1816 (Z T : List Nat)
    (h : Accept closingOdd Z (18::16::T)) :
    ∃ A, Z=6::9::8::A ∧ exitCarry A.reverse 0=0 ∧
      T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (18::16::T) h
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=9 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 16::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=8 := by omega
      have hgC : exitCarry C.reverse 0=0 := by omega
      subst c
      refine ⟨C,rfl,hgC,?_⟩
      simpa only [exitCarry,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv] using wt.2

/-- The reverse carry comes from the same untouched suffix. -/
theorem phase74_prefix698_preimages (P T : List Nat)
    (h : Accept closingEven P (6::9::8::T)) :
    ∃ a b c A, P=a::b::c::A ∧ (a=1 ∨ a=10) ∧
      ((b=8 ∧ c=0) ∨ (b=17 ∧ c=0) ∨ (b=17 ∧ c=9)) := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three closingEven P T 6 9 8 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := prefix_three closingEven a b c 6 9 8 A T rfl h
  change prefixFrame closingEven [a,b,c] (exitCarry A.reverse 1)=[6,9,8] at hp
  rw [formula74 a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  obtain ⟨hx,hcases⟩ := inverse74_698 a b c _ ha hb hc hk hp.1 hp.2.1 hp.2.2.1
  exact ⟨a,b,c,A,rfl,hx,hcases⟩

theorem preimage73_zero_source (P T : List Nat) (x y : Nat)
    (hx : x=1 ∨ x=10) (hy : y=8 ∨ y=17)
    (h : Accept f1 P (x::y::0::T)) :
    ∃ a b c A, P=a::b::c::A ∧
      ((x=1 ∧ y=8 ∧ a=10 ∧ b=3 ∧ c=10) ∨
       (x=1 ∧ y=17 ∧ a=10 ∧ b=8 ∧ c=0) ∨
       (x=10 ∧ y=8 ∧ a=14 ∧ b=13 ∧ c=9)) := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three f1 P T x y 0 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hg := ((accept1 (a::b::c::A) (x::y::0::T)).mp h).2.1
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three f1 a b c x y 0 A T rfl h
  rw [formula73] at hp
  simp only [List.cons.injEq] at hp
  have hi := inverse73_zero a b c _ x y ha hb hc hk hx hy hg
    hp.1 hp.2.1 hp.2.2.1
  exact ⟨a,b,c,A,rfl,hi⟩

/-- The preceding actual even edge rejects the remaining 10,8,0 branch. -/
theorem phase72_prefix1080_impossible (P T : List Nat)
    (h : Accept closing72 P (10::8::0::T)) : False := by
  obtain ⟨a,b,c,A,rfl⟩ := source_three closing72 P T 10 8 0 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := prefix_three closing72 a b c 10 8 0 A T rfl h
  change prefixFrame closing72 [a,b,c] (exitCarry A.reverse 1) =
    [10,8,0] at hp
  rw [formula72 a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  exact impossible72_1080 a b c _ ha hb hc hk hp.1 hp.2.1 hp.2.2.1

/-- Four shared actual incoming edges leave these two correlated source
prefixes. No existence or whole-pair exclusion is asserted. -/
theorem literal_closing_pair1816_predecessors (U V W Z T : List Nat)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (18::16::T)) :
    ∃ A B C, Z=6::9::8::A ∧ exitCarry A.reverse 0=0 ∧
      T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] ∧
      ((W=1::8::0::B ∧ V=10::3::10::C) ∨
       (W=10::8::0::B ∧ V=14::13::9::C)) := by
  obtain ⟨A,rfl,hgA,ht⟩ := preimage75_pair1816 Z T h75
  obtain ⟨x,b,c,B,rfl,hx,hcases⟩ := phase74_prefix698_preimages W A h74
  rcases hcases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨a,b,c,C,rfl,hi⟩ :=
      preimage73_zero_source V B x 8 hx (Or.inl rfl) h73
    rcases hi with hi|hi|hi
    · rcases hi with ⟨rfl,_,rfl,rfl,rfl⟩
      exact ⟨A,B,C,rfl,hgA,ht,Or.inl ⟨rfl,rfl⟩⟩
    · have hn := hi.2.1
      omega
    · rcases hi with ⟨rfl,_,rfl,rfl,rfl⟩
      exact ⟨A,B,C,rfl,hgA,ht,Or.inr ⟨rfl,rfl⟩⟩
  · obtain ⟨a,b,c,C,rfl,hi⟩ :=
      preimage73_zero_source V B x 17 hx (Or.inr rfl) h73
    rcases hi with hi|hi|hi
    · have hn := hi.2.1
      omega
    · rcases hi with ⟨rfl,_,rfl,rfl,rfl⟩
      exact False.elim (phase72_prefix1080_impossible U C h72)
    · have hn := hi.2.1
      omega
  · obtain ⟨a,b,c,C,rfl,hbad⟩ :=
      N228ClosingPair1814.preimage73 V B x hx h73
    exact False.elim (N228ClosingPair1814.phase72_forbidden U C a b c hbad h72)

/-- Every original lap uses its own actual 72,73,74,75 predecessor words.
The finite returned tail and its real last border are retained exactly. -/
theorem first228_pair1816_predecessors (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=18::16::T) :
    let s := (76*k.val+224)%228
    ∃ A B C, Q (s+3)=6::9::8::A ∧ exitCarry A.reverse 0=0 ∧
      T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] ∧
      ((Q (s+2)=1::8::0::B ∧ Q (s+1)=10::3::10::C) ∨
       (Q (s+2)=10::8::0::B ∧ Q (s+1)=14::13::9::C)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+224)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm : s%76=72 := by dsimp [s]; omega
  have hm1 : (s+1)%76=73 := by dsimp [s]; omega
  have hm2 : (s+2)%76=74 := by dsimp [s]; omega
  have hm3 : (s+3)%76=75 := by dsimp [s]; omega
  have hz : (s+4)%228=76*k.val := by dsimp [s]; omega
  have h72 : Accept closing72 (Q s) (Q (s+1)) := by
    simpa only [hm,table72,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h73 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table73,Nat.mod_eq_of_lt hs1,ha,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have h74 : Accept closingEven (Q (s+2)) (Q (s+3)) := by
    have ha : s+2+1=s+3 := by omega
    simpa only [hm2,table74,Nat.mod_eq_of_lt hs2,ha,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have h75 : Accept closingOdd (Q (s+3)) (18::16::T) := by
    have ha : s+3+1=s+4 := by omega
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha,hz,hroot] using hl (s+3) hs3
  exact literal_closing_pair1816_predecessors (Q s) (Q (s+1))
    (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75

#print axioms preimage75_pair1816
#print axioms phase74_prefix698_preimages
#print axioms preimage73_zero_source
#print axioms phase72_prefix1080_impossible
#print axioms literal_closing_pair1816_predecessors
#print axioms first228_pair1816_predecessors
end N228ClosingPair1816
