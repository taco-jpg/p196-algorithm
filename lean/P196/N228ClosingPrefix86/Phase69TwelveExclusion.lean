import P196.N228ClosingPrefix86.Phase69LowExclusion

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000


private theorem twelvecut_source_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x y : Nat) (gf : Geometry f)
    (h : Accept f P (x::y::T)) : ∃ a b A, P=a::b::A := by
  have hn := accepted_length f P (x::y::T) gf h
  cases P with
  | nil => simp at hn
  | cons a P =>
    cases P with
    | nil => simp at hn
    | cons b A => exact ⟨a,b,A,rfl⟩

private theorem twelvecut_prefix_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::A) (x::y::T)) :
    prefixFrame f [a,b] (exitCarry A.reverse f.highIn)=[x,y] := by
  have hp := take_window_prefix f [a,b] A
  have hw := h.2.2.1
  change frameWindow f ([a,b]++A)=f.targetLeft++(x::y::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem twelvecut_formula69_two (a b k : Nat) :
    prefixFrame f3 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,f3,digits,exitCarry]

private theorem twelvecut_formula68_three (a b c k : Nat)
    (hg : (a+(b+(c+k)/10)/10)/10=0) :
    prefixFrame closing68 [a,b,c] k =
      [(a+1)%10+9,
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  simp [prefixFrame,closing68,digits,exitCarry,hg]

private theorem twelvecut_head69 (a e x : Nat)
    (ha : a≤18) (he : e≤1) (hg : (a+e)/10=1)
    (hx : (a+1)%10+(a+e)%10=x) (hxs : x=4 ∨ x=13) :
    (x=4 ∧ a=11 ∧ e=1) ∨ (x=13 ∧ a=16 ∧ e=0) := by
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  have heq := Nat.mod_add_div (a+e) 10
  rw [hg] at heq
  rcases hq with hq | hq
  all_goals rw [hq] at hd
  all_goals rcases hxs with hxs | hxs
  all_goals omega

private theorem twelvecut_source_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (P T : List Nat) (x y z : Nat) (gf : Geometry f)
    (h : Accept f P (x::y::z::T)) : ∃ a b c A, P=a::b::c::A := by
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

private theorem twelvecut_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::T)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem twelvecut_window_head_lower (A T : List Nat) (l h L b x : Nat)
    (hw : window A l h [L] [b] []=x::T) : b≤x := by
  cases A with
  | nil =>
    have he := congrArg (fun X : List Nat => X.headD 0) hw
    simp [window,digits] at he
    omega
  | cons a A =>
    rw [window_cons] at hw
    have he := (List.cons.inj hw).1
    omega

private theorem twelvecut_second69_high (b k : Nat)
    (hb : b≤18) (hk : k≤1) (hg : (b+k)/10=1)
    (hy : (b+1)%10+(b+k)%10=7) : b=13 ∧ k=0 := by
  have hq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hd := Nat.mod_add_div (b+1) 10
  have he := Nat.mod_add_div (b+k) 10
  rw [hg] at he
  rcases hq with hq | hq
  all_goals rw [hq] at hd
  all_goals omega

private theorem twelvecut_scalar68 (b c k : Nat)
    (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hx : b%10+(7+(b+(c+k)/10)/10)%10=11)
    (hy : (c+b/10)%10+(b+(c+k)/10)%10=13) :
    8≤(c+k)%10 := by
  have he : (c+k)/10≤1 := by omega
  have hq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have hr : b/10=0 ∨ b/10=1 := by omega
  have hd := Nat.mod_add_div b 10
  have hb' : b=4 ∨ b=13 := by
    rcases hq with hq | hq
    all_goals rcases hr with hr | hr
    all_goals rw [hr] at hd
    all_goals simp only [hq,Nat.reduceAdd,Nat.reduceMod] at hx
    all_goals omega
  have hec : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hc' : (c=9 ∧ k=0) ∨ c=18 := by
    rcases hb' with rfl | rfl
    · have hcr : c/10=0 ∨ c/10=1 := by omega
      have hcd := Nat.mod_add_div c 10
      rcases hec with hec | hec
      all_goals rcases hcr with hcr | hcr
      all_goals rw [hcr] at hcd
      all_goals simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
      all_goals omega
    · have hcr : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
      have hcd := Nat.mod_add_div (c+1) 10
      rcases hec with hec | hec
      all_goals rcases hcr with hcr | hcr
      all_goals rw [hcr] at hcd
      all_goals simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
      all_goals omega
  rcases hc' with ⟨rfl,rfl⟩ | rfl
  · decide
  · have hk' : k=0 ∨ k=1 := by omega
    rcases hk' with rfl | rfl <;> decide

private theorem twelvecut_formula70_four_seven (c k : Nat)
    (hc : c≤18) (hk : k≤1) :
    prefixFrame closing70 [4,7,c] k=[10,11,c%10+(7+(c+k)/10)] := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hq with hq | hq <;>
    simp [prefixFrame,closing70,digits,exitCarry,hq]

private theorem twelvecut_scalar70 (c k : Nat) (hc : c≤18) (hk : k≤1)
    (he : c%10+(7+(c+k)/10)=12) : c=5 ∨ c=14 := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hr : c/10=0 ∨ c/10=1 := by omega
  have hd := Nat.mod_add_div c 10
  rcases hq with hq | hq
  all_goals rcases hr with hr | hr
  all_goals rw [hr] at hd
  all_goals rw [hq] at he
  all_goals omega

private theorem twelvecut_phase69_source47 (R T : List Nat)
    (h : Accept f3 R (4::7::T)) :
    ∃ E, R=11::13::E ∧ exitCarry E.reverse 0=0 := by
  obtain ⟨a,b,E,rfl⟩ := twelvecut_source_two f3 R T 4 7 (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hk : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hg := ((accept3 (a::b::E) (4::7::T)).mp h).2.1
  rw [high_cons,high_cons] at hg
  have hp := twelvecut_prefix_two f3 a b 4 7 E T rfl h
  change prefixFrame f3 [a,b] (exitCarry E.reverse 0)=[4,7] at hp
  rw [twelvecut_formula69_two] at hp
  simp only [List.cons.injEq] at hp
  have he : (b+exitCarry E.reverse 0)/10≤1 := by omega
  have hh := twelvecut_head69 a _ 4 ha he hg hp.1 (Or.inl rfl)
  rcases hh with ⟨_,ha11,he1⟩ | ⟨hbad,_⟩
  · subst a
    have hy := hp.2.1
    simp only [Nat.reduceAdd,Nat.reduceDiv] at hy
    have hb' := twelvecut_second69_high b _ hb hk he1 hy
    rcases hb' with ⟨hb13,hk0⟩
    subst b
    exact ⟨E,rfl,hk0⟩
  · omega

private theorem twelvecut_formula69_eleven_thirteen (d k : Nat)
    (hg : (d+k)/10=0) :
    prefixFrame f3 [11,13,d] k=[4,7,(d+1)%10+(d+k)%10] := by
  simp [prefixFrame,f3,digits,exitCarry,hg]

private theorem twelvecut_scalar69 (d k c : Nat)
    (hd : d≤18) (hk : k≤1) (hg : (d+k)/10=0)
    (he : (d+1)%10+(d+k)%10=c) (hc : c=5 ∨ c=14) : d≤6 := by
  have hlt : d+k<10 := by omega
  rw [Nat.mod_eq_of_lt hlt] at he
  have hq : (d+1)/10=0 ∨ (d+1)/10=1 := by omega
  have hdec := Nat.mod_add_div (d+1) 10
  rcases hq with hq | hq
  all_goals rw [hq] at hdec
  all_goals rcases hc with hc | hc
  all_goals omega

/-- The full phase68 border17 and actual carry guards force the
third physical target cell to be at least8 after prefix11,13. The
remaining source tail may be empty and is handled by the full window. -/
theorem phase68_prefix1113_third_lower (P T : List Nat) (z : Nat)
    (h : Accept closing68 P (11::13::z::T)) : 8≤z := by
  obtain ⟨a,b,c,A,rfl⟩ := twelvecut_source_three closing68 P T 11 13 z (by decide) h
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have hk := exit_bound A.reverse 1 (by decide)
    (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
  have hgate : exitCarry (a::b::c::A).reverse 1=0 := by
    have hh := h.2.1
    change (if exitCarry (a::b::c::A).reverse 1=0 then true else false)=true at hh
    by_cases hz : exitCarry (a::b::c::A).reverse 1=0
    · exact hz
    · rw [if_neg hz] at hh
      cases hh
  have hg := hgate
  rw [high_cons,high_cons,high_cons] at hg
  have hp := take_window_prefix closing68 [a,b,c] A
  have hz := h.2.2.1
  change frameWindow closing68 ([a,b,c]++A)=[17]++(11::13::z::T)++[] at hz
  rw [hz] at hp
  have hp' : prefixFrame closing68 [a,b,c] (exitCarry A.reverse 1)=[17,11,13] := by
    simpa using hp.symm
  rw [twelvecut_formula68_three a b c _ hg] at hp'
  simp only [List.cons.injEq] at hp'
  have hcq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have ha7 := N228ClosingPrefix856EightEdges.Finite.head68 a _ ha hbq hg hp'.1
  subst a
  have hx : b%10+(7+(b+(c+exitCarry A.reverse 1)/10)/10)%10=11 := by
    simpa using hp'.2.1
  have hy : (c+b/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=13 := by
    simpa using hp'.2.2.1
  have hsmall := twelvecut_scalar68 b c _ hb hc hk hx hy
  let L : Nat := if exitCarry (7::b::c::A) 1=0 then 0 else 1
  have hwin : window (7::b::c::A) 1 1 [L] [9] []=17::11::13::z::T := by
    have hw := h.2.2.1
    by_cases hl : exitCarry (7::b::c::A) 1=0
    all_goals simpa only [L,frameWindow,closing68,hl,hgate,if_pos,if_neg,
      List.cons_append,List.nil_append,List.append_nil] using hw
  have hdrop : window A ((c+b/10)/10) 1 [L]
      [(c+exitCarry A.reverse 1)%10] []=z::T := by
    have hh := congrArg (fun W : List Nat => W.drop 3) hwin
    simpa only [window_cons,List.drop_succ_cons,List.drop_zero,
      Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
  have hhead := twelvecut_window_head_lower A T ((c+b/10)/10) 1 L
    ((c+exitCarry A.reverse 1)%10) z hdrop
  omega

/-- The same three actual consecutive windows cannot end in the
phase71 triple10,11,12. Both physical tails and the reverse-input0
carry obtained from the actual phase69 high guard are preserved. -/
theorem phases68_69_70_no_prefix101112 (P R S T : List Nat)
    (h68 : Accept closing68 P R) (h69 : Accept f3 R S)
    (h70 : Accept closing70 S (10::11::12::T)) : False := by
  obtain ⟨D,hD⟩ := phases68_69_70_ten_pair_sources P R S T 11 12
    (Or.inr rfl) h68 h69 h70
  rcases hD with ⟨hbad,_⟩ | ⟨_,hS⟩
  · omega
  · subst S
    have hn := accepted_length closing70 (4::7::D) (10::11::12::T) (by decide) h70
    obtain ⟨c,A,rfl⟩ : ∃ c A, D=c::A := by
      cases D with
      | nil => simp at hn
      | cons c A => exact ⟨c,A,rfl⟩
    have hc := h70.1 c (by simp)
    have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
      (fun x hx => h70.1 x (by simp [List.mem_reverse.mp hx]))
    have hp := twelvecut_prefix_three closing70 4 7 c 10 11 12 A T rfl h70
    change prefixFrame closing70 [4,7,c] (exitCarry A.reverse 0)=[10,11,12] at hp
    rw [twelvecut_formula70_four_seven c _ hc hk] at hp
    have he70 := (List.cons.inj (List.cons.inj (List.cons.inj hp).2).2).1
    have hc' := twelvecut_scalar70 c _ hc hk he70
    obtain ⟨E,rfl,hE⟩ := twelvecut_phase69_source47 R (c::A) h69
    have hn' := accepted_length f3 (11::13::E) (4::7::c::A) (by decide) h69
    obtain ⟨d,F,rfl⟩ : ∃ d F, E=d::F := by
      cases E with
      | nil => simp at hn'
      | cons d F => exact ⟨d,F,rfl⟩
    have hd := h69.1 d (by simp)
    have hk' : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
      (fun x hx => h69.1 x (by simp [List.mem_reverse.mp hx]))
    rw [high_cons] at hE
    have hp' := twelvecut_prefix_three f3 11 13 d 4 7 c F A rfl h69
    change prefixFrame f3 [11,13,d] (exitCarry F.reverse 0)=[4,7,c] at hp'
    rw [twelvecut_formula69_eleven_thirteen d _ hE] at hp'
    have he69 := (List.cons.inj (List.cons.inj (List.cons.inj hp').2).2).1
    have hsmall := twelvecut_scalar69 d _ c hd hk' hE he69 hc'
    have hlarge := phase68_prefix1113_third_lower P F d h68
    omega

/-- Each independent original lap has the same three actual edges;
no leading-root or fixed-width premise is required for this exclusion. -/
theorem first228_no_phase223_prefix101112 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+223)%228)=10::11::12::T) : False := by
  let s := (76*k.val+220)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=68 := by dsimp [s]; omega
  have hm1 : (s+1)%76=69 := by dsimp [s]; omega
  have hm2 : (s+2)%76=70 := by dsimp [s]; omega
  have hr3 : s+3=(76*k.val+223)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h68 : Accept closing68 (Q s) (Q (s+1)) := by
    simpa only [hm0,table68,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h69 : Accept f3 (Q (s+1)) (Q (s+2)) := by
    have hadd : s+1+1=s+2 := by omega
    simpa only [hm1,table69,hadd,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have h70 : Accept closing70 (Q (s+2)) (Q (s+3)) := by
    have hadd : s+2+1=s+3 := by omega
    simpa only [hm2,table70,hadd,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have ht' : Q (s+3)=10::11::12::T := by rw [hr3]; exact ht
  rw [ht'] at h70
  exact phases68_69_70_no_prefix101112 (Q s) (Q (s+1)) (Q (s+2)) T h68 h69 h70

/-- Removing the two phase71 third12 alternatives leaves two necessary
families. The same four tails, every phase70..73 word and all previously
proved suffix carries remain correlated on the same independent lap. -/
theorem first228_prefix86_phase70_two_cases (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ A B C D,
      (Q ((76*k.val+225)%228)=10::5::10::B ∧
        exitCarry B.reverse 0=0 ∧ Q ((76*k.val+222)%228)=4::7::D ∧
        Q ((76*k.val+224)%228)=1::4::15::A ∧
        Q ((76*k.val+223)%228)=10::11::17::C ∧ exitCarry C.reverse 0=0) ∨
      (Q ((76*k.val+225)%228)=10::5::9::B ∧
        exitCarry B.reverse 0=1 ∧ Q ((76*k.val+222)%228)=4::7::D ∧
        Q ((76*k.val+224)%228)=1::4::14::A ∧
        Q ((76*k.val+223)%228)=10::11::16::C ∧ exitCarry C.reverse 0=1) := by
  obtain ⟨A,B,C,D,hcases⟩ := first228_prefix86_phase70_four_cases Q h k T hroot
  rcases hcases with ⟨h73,hB,h70,hcases⟩ | ⟨h73,hB,h70,hcases⟩
  · rcases hcases with ⟨_,h71,_⟩ | hrest
    · exact False.elim (first228_no_phase223_prefix101112 Q h k C h71)
    · exact ⟨A,B,C,D,Or.inl ⟨h73,hB,h70,hrest⟩⟩
  · rcases hcases with ⟨_,h71,_⟩ | hrest
    · exact False.elim (first228_no_phase223_prefix101112 Q h k C h71)
    · exact ⟨A,B,C,D,Or.inr ⟨h73,hB,h70,hrest⟩⟩

#print axioms phase68_prefix1113_third_lower
#print axioms phases68_69_70_no_prefix101112
#print axioms first228_no_phase223_prefix101112
#print axioms first228_prefix86_phase70_two_cases
end N228ClosingPrefix86
