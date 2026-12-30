import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase62Exclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem head62_cases (a p x : Nat)
    (ha : a≤18) (hp : p≤1)
    (hx : x=4 ∨ x=8 ∨ x=9)
    (h0 : (a+1)%10+(1+(a+p)/10)=x) :
    (x=4 ∧ (a=2 ∨ a=11)) ∨
      (x=8 ∧ (a=6 ∨ a=15)) ∨
      (x=9 ∧ (a=7 ∨ a=16)) := by
  have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hg : (a+p)/10=0 ∨ (a+p)/10=1 := by omega
  have hl := Nat.mod_add_div (a+1) 10
  have hr := Nat.mod_add_div (a+p) 10
  rcases hx with rfl|rfl|rfl
  all_goals rcases hq with hq|hq
  all_goals rcases hg with hg|hg
  all_goals rw [hq] at hl
  all_goals rw [hg] at hr h0
  all_goals omega

private theorem formula62_three (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closing62 [a,b,c] k =
      [(a+1)%10+(1+(a+(b+(c+k)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10] := by
  have hcq : (c+k)/10≤1 := by omega
  have hbq : (b+(c+k)/10)/10≤1 := by omega
  have haq : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases haq with haq|haq <;>
    simp [prefixFrame,closing62,digits,exitCarry,haq]

private theorem preimage_second62_ten (a b q : Nat)
    (ha : a=6 ∨ a=15) (hb : b≤18) (hq : q≤1)
    (h1 : (b+(a+1)/10)%10+(a+(b+q)/10)%10=10) :
    (b=4 ∧ (b+q)/10=0) ∨ (b=13 ∧ (b+q)/10=1) := by
  have hp : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hb0 := Nat.mod_add_div b 10
  have hb1 := Nat.mod_add_div (b+1) 10
  have hbq := Nat.mod_add_div (b+q) 10
  rcases ha with rfl|rfl
  all_goals rcases hp with hp|hp
  all_goals
    simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
    omega

private theorem preimage_second62_twelve (a b q : Nat)
    (ha : a=6 ∨ a=15) (hb : b≤18) (hq : q≤1)
    (h1 : (b+(a+1)/10)%10+(a+(b+q)/10)%10=12) :
    (b=6 ∧ (b+q)/10=0) ∨ (b=15 ∧ (b+q)/10=1) := by
  have hp : (b+q)/10=0 ∨ (b+q)/10=1 := by omega
  have hb0 := Nat.mod_add_div b 10
  have hb1 := Nat.mod_add_div (b+1) 10
  have hbq := Nat.mod_add_div (b+q) 10
  rcases ha with rfl|rfl
  all_goals rcases hp with hp|hp
  all_goals
    simp only [hp,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h1
    omega

private theorem preimage_third62_ten_ten (a b c k : Nat)
    (ha : a=6 ∨ a=15)
    (hb : (b=4 ∧ (b+(c+k)/10)/10=0) ∨
      (b=13 ∧ (b+(c+k)/10)/10=1))
    (hc : c≤18) (hk : k≤1)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=10) :
    (c=6 ∧ (c+k)/10=0) ∨ (c=15 ∧ (c+k)/10=1) := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hd0 := Nat.mod_add_div c 10
  have hd1 := Nat.mod_add_div (c+1) 10
  have hdk := Nat.mod_add_div (c+k) 10
  rcases ha with rfl|rfl
  all_goals rcases hb with ⟨rfl,hp⟩|⟨rfl,hp⟩
  all_goals rcases hq with hq|hq
  all_goals rw [hq] at hdk
  all_goals
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2
    omega

private theorem preimage_third62_ten_thirteen (a b c k : Nat)
    (ha : a=6 ∨ a=15)
    (hb : (b=4 ∧ (b+(c+k)/10)/10=0) ∨
      (b=13 ∧ (b+(c+k)/10)/10=1))
    (hc : c≤18) (hk : k≤1)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=13) :
    (b=4 ∧ c=9 ∧ k=0 ∧ (c+k)/10=0) ∨
      (c=18 ∧ (c+k)/10=1) := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hd0 := Nat.mod_add_div c 10
  have hd1 := Nat.mod_add_div (c+1) 10
  have hdk := Nat.mod_add_div (c+k) 10
  rcases ha with rfl|rfl
  all_goals rcases hb with ⟨rfl,hp⟩|⟨rfl,hp⟩
  all_goals rcases hq with hq|hq
  all_goals rw [hq] at hdk
  all_goals
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2
    omega

private theorem preimage_third62_twelve_thirteen (a b c k : Nat)
    (ha : a=6 ∨ a=15)
    (hb : (b=6 ∧ (b+(c+k)/10)/10=0) ∨
      (b=15 ∧ (b+(c+k)/10)/10=1))
    (hc : c≤18) (hk : k≤1)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=13) :
    (c=7 ∧ (c+k)/10=0) ∨ (c=16 ∧ (c+k)/10=1) := by
  have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hd0 := Nat.mod_add_div c 10
  have hd1 := Nat.mod_add_div (c+1) 10
  have hdk := Nat.mod_add_div (c+k) 10
  rcases ha with rfl|rfl
  all_goals rcases hb with ⟨rfl,hp⟩|⟨rfl,hp⟩
  all_goals rcases hq with hq|hq
  all_goals rw [hq] at hdk
  all_goals
    simp only [hq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h2
    omega

private theorem phase62_actual_three (P T : List Nat) (B C : Nat)
    (h62 : Accept closing62 P (8::B::C::T)) :
    ∃ a b c F, P=a::b::c::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧ c≤18 ∧
      exitCarry F.reverse 1≤1 ∧ (a=6 ∨ a=15) ∧
      (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10=B ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10=C := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three closing62 P T 8 B C (by decide) h62
  have ha : a≤18 := h62.1 a (by simp)
  have hb : b≤18 := h62.1 b (by simp)
  have hc : c≤18 := h62.1 c (by simp)
  have bF : bounded F := fun v hv => h62.1 v (by simp [hv])
  have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hp := prefix_three closing62 a b c 8 B C F T rfl h62
  change prefixFrame closing62 [a,b,c] (exitCarry F.reverse 1)=[8,B,C] at hp
  rw [formula62_three a b c _ ha hb hc hk] at hp
  simp only [List.cons.injEq] at hp
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hbp : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have hh := head62_cases a ((b+(c+exitCarry F.reverse 1)/10)/10) 8
    ha hbp (Or.inr (Or.inl rfl)) hp.1
  have haa : a=6 ∨ a=15 := by
    rcases hh with ⟨hx,haa⟩|⟨hx,haa⟩|⟨hx,haa⟩
    · omega
    · exact haa
    · omega
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,haa,hp.2.1,hp.2.2.1⟩

/-- Necessary phase62 preimages of the actual target8,10,10. Each
returned nested carry belongs to the same physical source remainder. -/
theorem phase62_prefix81010_preimages (P T : List Nat)
    (h62 : Accept closing62 P (8::10::10::T)) :
    ∃ a b c F, P=a::b::c::F ∧ bounded F ∧ exitCarry F.reverse 1≤1 ∧
      (a=6 ∨ a=15) ∧
      ((b=4 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (b=13 ∧ exitCarry (b::c::F).reverse 1=1)) ∧
      ((c=6 ∧ exitCarry (c::F).reverse 1=0) ∨
       (c=15 ∧ exitCarry (c::F).reverse 1=1)) := by
  obtain ⟨a,b,c,F,hP,bF,ha,hb,hc,hk,haa,h1,h2⟩ :=
    phase62_actual_three P T 10 10 h62
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := preimage_second62_ten a b ((c+exitCarry F.reverse 1)/10) haa hb hq h1
  have hthird := preimage_third62_ten_ten a b c _ haa hp hc hk h2
  exact ⟨a,b,c,F,hP,bF,hk,haa,
    by simpa only [high_cons] using hp,
    by simpa only [high_cons] using hthird⟩

/-- The third9 alternative at target8,10,13 retains both source-second4
and reverse-input1 carry0 of the actual remaining tail. -/
theorem phase62_prefix81013_preimages (P T : List Nat)
    (h62 : Accept closing62 P (8::10::13::T)) :
    ∃ a b c F, P=a::b::c::F ∧ bounded F ∧ exitCarry F.reverse 1≤1 ∧
      (a=6 ∨ a=15) ∧
      ((b=4 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (b=13 ∧ exitCarry (b::c::F).reverse 1=1)) ∧
      ((b=4 ∧ c=9 ∧ exitCarry F.reverse 1=0 ∧
          exitCarry (c::F).reverse 1=0) ∨
       (c=18 ∧ exitCarry (c::F).reverse 1=1)) := by
  obtain ⟨a,b,c,F,hP,bF,ha,hb,hc,hk,haa,h1,h2⟩ :=
    phase62_actual_three P T 10 13 h62
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := preimage_second62_ten a b ((c+exitCarry F.reverse 1)/10) haa hb hq h1
  have hthird := preimage_third62_ten_thirteen a b c _ haa hp hc hk h2
  exact ⟨a,b,c,F,hP,bF,hk,haa,
    by simpa only [high_cons] using hp,
    by simpa only [high_cons] using hthird⟩

/-- Necessary phase62 preimages of the actual target8,12,13. The
source-second and source-third alternatives retain their distinct carries. -/
theorem phase62_prefix81213_preimages (P T : List Nat)
    (h62 : Accept closing62 P (8::12::13::T)) :
    ∃ a b c F, P=a::b::c::F ∧ bounded F ∧ exitCarry F.reverse 1≤1 ∧
      (a=6 ∨ a=15) ∧
      ((b=6 ∧ exitCarry (b::c::F).reverse 1=0) ∨
       (b=15 ∧ exitCarry (b::c::F).reverse 1=1)) ∧
      ((c=7 ∧ exitCarry (c::F).reverse 1=0) ∨
       (c=16 ∧ exitCarry (c::F).reverse 1=1)) := by
  obtain ⟨a,b,c,F,hP,bF,ha,hb,hc,hk,haa,h1,h2⟩ :=
    phase62_actual_three P T 12 13 h62
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hp := preimage_second62_twelve a b ((c+exitCarry F.reverse 1)/10) haa hb hq h1
  have hthird := preimage_third62_twelve_thirteen a b c _ haa hp hc hk h2
  exact ⟨a,b,c,F,hP,bF,hk,haa,
    by simpa only [high_cons] using hp,
    by simpa only [high_cons] using hthird⟩

#print axioms phase62_prefix81010_preimages
#print axioms phase62_prefix81013_preimages
#print axioms phase62_prefix81213_preimages
end N228ClosingPrefix85
