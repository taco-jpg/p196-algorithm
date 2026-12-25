import P196.N228ClosingPrefix86.Phase71FiveCases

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

private theorem pair_source_two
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

private theorem pair_prefix_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::A) (x::y::T)) :
    prefixFrame f [a,b] (exitCarry A.reverse f.highIn)=[x,y] := by
  have hp := take_window_prefix f [a,b] A
  have hw := h.2.2.1
  change frameWindow f ([a,b]++A)=f.targetLeft++(x::y::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem pair_formula70_two (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing70 [a,b] k =
      [(a+1)%10+(5+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hbq : (b+k)/10≤1 := by omega
  have haq : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing70,digits,exitCarry,haq]

private theorem pair_formula69_two (a b k : Nat) :
    prefixFrame f3 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,f3,digits,exitCarry]

private theorem pair_formula68_three (a b c k : Nat)
    (hg : (a+(b+(c+k)/10)/10)/10=0) :
    prefixFrame closing68 [a,b,c] k =
      [(a+1)%10+9,
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  simp [prefixFrame,closing68,digits,exitCarry,hg]

private theorem pair_head70_ten (a e : Nat) (ha : a≤18) (he : e≤1)
    (h : (a+1)%10+(5+(a+e)/10)=10) : a=4 ∨ a=13 := by
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hg : (a+e)/10=0 ∨ (a+e)/10=1 := by omega
  have hd := Nat.mod_add_div (a+1) 10
  rcases hq with hq | hq
  all_goals rcases hg with hg | hg
  all_goals rw [hq] at hd
  all_goals rw [hg] at h
  all_goals omega

private theorem pair_inverse70_ten_nine (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hx : (a+1)%10+(5+(a+(b+k)/10)/10)=10)
    (hy : (b+(a+1)/10)%10+(a+(b+k)/10)%10=9) :
    (a=4 ∨ a=13) ∧ (b=5 ∨ b=14) := by
  have he : (b+k)/10≤1 := by omega
  have hec : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have ha' := pair_head70_ten a _ ha he hx
  refine ⟨ha',?_⟩
  rcases ha' with rfl | rfl
  · have hq : b/10=0 ∨ b/10=1 := by omega
    have hd := Nat.mod_add_div b 10
    rcases hec with hec | hec
    all_goals rcases hq with hq | hq
    all_goals rw [hq] at hd
    all_goals simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
    all_goals omega
  · have hq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    rcases hec with hec | hec
    all_goals rcases hq with hq | hq
    all_goals rw [hq] at hd
    all_goals simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    all_goals omega

private theorem pair_head69 (a e x : Nat)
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

private theorem pair_second69_high (b k y : Nat)
    (hb : b≤18) (hk : k≤1) (hg : (b+k)/10=1)
    (hy : (b+1)%10+(b+k)%10=y) (hys : y=5 ∨ y=14) :
    (y=5 ∧ b=12 ∧ k=0) ∨ (y=14 ∧ b=16 ∧ k=1) := by
  have hq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hd := Nat.mod_add_div (b+1) 10
  have he := Nat.mod_add_div (b+k) 10
  rw [hg] at he
  rcases hq with hq | hq
  all_goals rw [hq] at hd
  all_goals rcases hys with hys | hys
  all_goals omega

private theorem pair_second69_low (b k y : Nat)
    (hb : b≤18) (hk : k≤1) (hg : (b+k)/10=0)
    (hy : (b+1)%10+(b+k)%10=y) (hys : y=5 ∨ y=14) :
    (y=5 ∧ b=2 ∧ k=0) ∨ (y=14 ∧ b=6 ∧ k=1) := by
  have hq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hd := Nat.mod_add_div (b+1) 10
  have he := Nat.mod_add_div (b+k) 10
  rw [hg] at he
  rcases hq with hq | hq
  all_goals rw [hq] at hd
  all_goals rcases hys with hys | hys
  all_goals omega

private theorem pair_scalar68_eleven (b c k y : Nat)
    (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hx : b%10+(7+(b+(c+k)/10)/10)%10=11)
    (hy : (c+b/10)%10+(b+(c+k)/10)%10=y) : y≤14 := by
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
  rcases hb' with rfl | rfl
  · have hrem : c%10<10 := Nat.mod_lt _ (by decide)
    rcases hec with hec | hec
    all_goals simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hy
    all_goals omega
  · have hrem : (c+1)%10<10 := Nat.mod_lt _ (by decide)
    rcases hec with hec | hec
    all_goals simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    all_goals omega

private theorem pair_scalar68_sixteen (b c k y : Nat)
    (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hx : b%10+(7+(b+(c+k)/10)/10)%10=16)
    (hy : (c+b/10)%10+(b+(c+k)/10)%10=y) : 8≤y := by
  have he : (c+k)/10≤1 := by omega
  have hq : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have hr : b/10=0 ∨ b/10=1 := by omega
  have hd := Nat.mod_add_div b 10
  have hb' : b=9 ∨ b=18 := by
    rcases hq with hq | hq
    all_goals rcases hr with hr | hr
    all_goals rw [hr] at hd
    all_goals simp only [hq,Nat.reduceAdd,Nat.reduceMod] at hx
    all_goals omega
  have hec : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  rcases hb' with rfl | rfl
  · rcases hec with hec | hec
    · have hcsmall : c<10 := by omega
      simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,
        Nat.mod_eq_of_lt hcsmall] at hy
      omega
    · simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hx
      omega
  · rcases hec with hec | hec
    all_goals simp only [hec,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hy
    all_goals omega

private theorem pair_phase68_bounds (P T : List Nat) (x y : Nat)
    (hw : 3≤P.length) (h : Accept closing68 P (x::y::T)) :
    (x=11 → y≤14) ∧ (x=16 → 8≤y) := by
  obtain ⟨a,b,c,A,rfl⟩ : ∃ a b c A, P=a::b::c::A := by
    cases P with
    | nil => simp at hw
    | cons a P =>
      cases P with
      | nil => simp at hw
      | cons b P =>
        cases P with
        | nil => simp at hw
        | cons c A => exact ⟨a,b,c,A,rfl⟩
  have ha := h.1 a (by simp)
  have hb := h.1 b (by simp)
  have hc := h.1 c (by simp)
  have bA : bounded A := fun z hz => h.1 z (by simp [hz])
  have hk := exit_bound A.reverse 1 (by decide)
    (fun z hz => bA z (List.mem_reverse.mp hz))
  have hg : exitCarry (a::b::c::A).reverse 1=0 := by
    have hh := h.2.1
    change (if exitCarry (a::b::c::A).reverse 1=0 then true else false)=true at hh
    by_cases hz : exitCarry (a::b::c::A).reverse 1=0
    · exact hz
    · rw [if_neg hz] at hh
      cases hh
  rw [high_cons,high_cons,high_cons] at hg
  have hp := take_window_prefix closing68 [a,b,c] A
  have hz := h.2.2.1
  change frameWindow closing68 ([a,b,c]++A)=[17]++(x::y::T)++[] at hz
  rw [hz] at hp
  have hp' : prefixFrame closing68 [a,b,c] (exitCarry A.reverse 1)=[17,x,y] := by
    simpa using hp.symm
  rw [pair_formula68_three a b c _ hg] at hp'
  simp only [List.cons.injEq] at hp'
  have hcq : (c+exitCarry A.reverse 1)/10≤1 := by omega
  have hbq : (b+(c+exitCarry A.reverse 1)/10)/10≤1 := by omega
  have ha7 := N228ClosingPrefix856EightEdges.Finite.head68 a _ ha hbq hg hp'.1
  subst a
  have hx : b%10+(7+(b+(c+exitCarry A.reverse 1)/10)/10)%10=x := by
    simpa using hp'.2.1
  have hy : (c+b/10)%10+(b+(c+exitCarry A.reverse 1)/10)%10=y := by
    simpa using hp'.2.2.1
  constructor
  · intro hx11
    rw [hx11] at hx
    exact pair_scalar68_eleven b c _ y hb hc hk hx hy
  · intro hx16
    rw [hx16] at hx
    exact pair_scalar68_sixteen b c _ y hb hc hk hx hy

private theorem pair_literal_68_69_nine (P R T : List Nat) (x y : Nat)
    (hw : 3≤P.length) (hx : x=4 ∨ x=13) (hy : y=5 ∨ y=14)
    (h68 : Accept closing68 P R) (h69 : Accept f3 R (x::y::T)) :
    x=4 ∧ y=5 := by
  obtain ⟨a,b,A,rfl⟩ := pair_source_two f3 R T x y (by decide) h69
  have ha := h69.1 a (by simp)
  have hb := h69.1 b (by simp)
  have hk : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun z hz => h69.1 z (by simp [List.mem_reverse.mp hz]))
  have hg := ((accept3 (a::b::A) (x::y::T)).mp h69).2.1
  rw [high_cons,high_cons] at hg
  have hp := pair_prefix_two f3 a b x y A T rfl h69
  change prefixFrame f3 [a,b] (exitCarry A.reverse 0)=[x,y] at hp
  rw [pair_formula69_two] at hp
  simp only [List.cons.injEq] at hp
  have he : (b+exitCarry A.reverse 0)/10≤1 := by omega
  have hhead := pair_head69 a _ x ha he hg hp.1 hx
  rcases hhead with ⟨rfl,rfl,he⟩ | ⟨rfl,rfl,he⟩
  · have hs : (b+1)%10+(b+exitCarry A.reverse 0)%10=y := by
      simpa using hp.2.1
    rcases pair_second69_high b _ y hb hk he hs hy with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · exact ⟨rfl,rfl⟩
    · have hbad := (pair_phase68_bounds P A 11 16 hw h68).1 rfl
      omega
  · have hs : (b+1)%10+(b+exitCarry A.reverse 0)%10=y := by
      simpa using hp.2.1
    rcases pair_second69_low b _ y hb hk he hs hy with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
    · have hbad := (pair_phase68_bounds P A 16 2 hw h68).2 rfl
      omega
    · have hbad := (pair_phase68_bounds P A 16 6 hw h68).2 rfl
      omega

/-- The three actual incoming edges force source pair4,5 for target10,9
and source pair4,7 for target10,11. A third target cell supplies the
physical length needed by the complete phase68 window with left border17. -/
theorem phases68_69_70_ten_pair_sources (P R S T : List Nat) (y z : Nat)
    (hy : y=9 ∨ y=11)
    (h68 : Accept closing68 P R) (h69 : Accept f3 R S)
    (h70 : Accept closing70 S (10::y::z::T)) :
    ∃ D, (y=9 ∧ S=4::5::D) ∨ (y=11 ∧ S=4::7::D) := by
  have hn68 := accepted_length closing68 P R (by decide) h68
  have hn69 := accepted_length f3 R S (by decide) h69
  have hn70 := accepted_length closing70 S (10::y::z::T) (by decide) h70
  have hw : 3≤P.length := by simp only [List.length_cons] at hn70; omega
  rcases hy with rfl | rfl
  · obtain ⟨a,b,D,rfl⟩ := pair_source_two closing70 S (z::T) 10 9 (by decide) h70
    have ha := h70.1 a (by simp)
    have hb := h70.1 b (by simp)
    have hk : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
      (fun z hz => h70.1 z (by simp [List.mem_reverse.mp hz]))
    have hp := pair_prefix_two closing70 a b 10 9 D (z::T) rfl h70
    change prefixFrame closing70 [a,b] (exitCarry D.reverse 0)=[10,9] at hp
    rw [pair_formula70_two a b _ ha hb hk] at hp
    simp only [List.cons.injEq] at hp
    obtain ⟨ha',hb'⟩ := pair_inverse70_ten_nine a b _ ha hb hk hp.1 hp.2.1
    obtain ⟨rfl,rfl⟩ := pair_literal_68_69_nine P R D a b hw ha' hb' h68 h69
    exact ⟨D,Or.inl ⟨rfl,rfl⟩⟩
  · obtain ⟨a,b,D,rfl,ha,hb⟩ := phase70_prefix1011_preimage S (z::T) h70
    obtain ⟨rfl,rfl⟩ := literal_68_69_pair P R D a b hw ha hb h68 h69
    exact ⟨D,Or.inr ⟨rfl,rfl⟩⟩

/-- The same complete words at original indices220,221,222,223 are used
for each independent Fin3 lap. No leading-root or fixed-width premise is added. -/
theorem first228_phase223_ten_pair_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (y z : Nat) (T : List Nat) (hy : y=9 ∨ y=11)
    (ht : Q ((76*k.val+223)%228)=10::y::z::T) :
    ∃ D, (y=9 ∧ Q ((76*k.val+222)%228)=4::5::D) ∨
      (y=11 ∧ Q ((76*k.val+222)%228)=4::7::D) := by
  let s := (76*k.val+220)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=68 := by dsimp [s]; omega
  have hm1 : (s+1)%76=69 := by dsimp [s]; omega
  have hm2 : (s+2)%76=70 := by dsimp [s]; omega
  have hr2 : s+2=(76*k.val+222)%228 := by dsimp [s]; omega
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
  have ht' : Q (s+3)=10::y::z::T := by rw [hr3]; exact ht
  rw [ht'] at h70
  obtain ⟨D,hD⟩ := phases68_69_70_ten_pair_sources (Q s) (Q (s+1)) (Q (s+2)) T y z hy h68 h69 h70
  refine ⟨D,?_⟩
  simpa only [hr2] using hD

/-- The five necessary original leading86 families retain every phase71,
phase72 and phase73 tail/carry correlation and now include the same phase70
source pair. This states no existence or whole-prefix exclusion. -/
theorem first228_prefix86_phase70_pairs (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ A B C D,
      ((Q ((76*k.val+225)%228)=10::1::0::B ∧
        exitCarry B.reverse 0=0 ∧ Q ((76*k.val+222)%228)=4::5::D ∧
        Q ((76*k.val+224)%228)=1::0::0::A ∧
        Q ((76*k.val+223)%228)=10::9::9::C ∧ exitCarry C.reverse 0=1) ∨
       (Q ((76*k.val+225)%228)=10::5::10::B ∧
        exitCarry B.reverse 0=0 ∧ Q ((76*k.val+222)%228)=4::7::D ∧
        ((Q ((76*k.val+224)%228)=1::4::6::A ∧
          Q ((76*k.val+223)%228)=10::11::12::C ∧ exitCarry C.reverse 0=1) ∨
         (Q ((76*k.val+224)%228)=1::4::15::A ∧
          Q ((76*k.val+223)%228)=10::11::17::C ∧ exitCarry C.reverse 0=0))) ∨
       (Q ((76*k.val+225)%228)=10::5::9::B ∧
        exitCarry B.reverse 0=1 ∧ Q ((76*k.val+222)%228)=4::7::D ∧
        ((Q ((76*k.val+224)%228)=1::4::5::A ∧
          Q ((76*k.val+223)%228)=10::11::12::C ∧ exitCarry C.reverse 0=0) ∨
         (Q ((76*k.val+224)%228)=1::4::14::A ∧
          Q ((76*k.val+223)%228)=10::11::16::C ∧ exitCarry C.reverse 0=1)))) := by
  obtain ⟨A,B,C,hcases⟩ := first228_prefix86_phase71_five_cases Q h k T hroot
  rcases hcases with ⟨h73,hB,h72,h71,hC⟩ | ⟨h73,hB,hm⟩ | ⟨h73,hB,hh⟩
  · obtain ⟨D,hD⟩ := first228_phase223_ten_pair_sources Q h k 9 9 C (Or.inl rfl) h71
    rcases hD with ⟨_,hD⟩ | ⟨hbad,_⟩
    · exact ⟨A,B,C,D,Or.inl ⟨h73,hB,hD,h72,h71,hC⟩⟩
    · omega
  · rcases hm with ⟨h72,h71,hC⟩ | ⟨h72,h71,hC⟩
    · obtain ⟨D,hD⟩ := first228_phase223_ten_pair_sources Q h k 11 12 C (Or.inr rfl) h71
      rcases hD with ⟨hbad,_⟩ | ⟨_,hD⟩
      · omega
      · exact ⟨A,B,C,D,Or.inr (Or.inl ⟨h73,hB,hD,Or.inl ⟨h72,h71,hC⟩⟩)⟩
    · obtain ⟨D,hD⟩ := first228_phase223_ten_pair_sources Q h k 11 17 C (Or.inr rfl) h71
      rcases hD with ⟨hbad,_⟩ | ⟨_,hD⟩
      · omega
      · exact ⟨A,B,C,D,Or.inr (Or.inl ⟨h73,hB,hD,Or.inr ⟨h72,h71,hC⟩⟩)⟩
  · rcases hh with ⟨h72,h71,hC⟩ | ⟨h72,h71,hC⟩
    · obtain ⟨D,hD⟩ := first228_phase223_ten_pair_sources Q h k 11 12 C (Or.inr rfl) h71
      rcases hD with ⟨hbad,_⟩ | ⟨_,hD⟩
      · omega
      · exact ⟨A,B,C,D,Or.inr (Or.inr ⟨h73,hB,hD,Or.inl ⟨h72,h71,hC⟩⟩)⟩
    · obtain ⟨D,hD⟩ := first228_phase223_ten_pair_sources Q h k 11 16 C (Or.inr rfl) h71
      rcases hD with ⟨hbad,_⟩ | ⟨_,hD⟩
      · omega
      · exact ⟨A,B,C,D,Or.inr (Or.inr ⟨h73,hB,hD,Or.inr ⟨h72,h71,hC⟩⟩)⟩

#print axioms phases68_69_70_ten_pair_sources
#print axioms first228_phase223_ten_pair_sources
#print axioms first228_prefix86_phase70_pairs
end N228ClosingPrefix86
