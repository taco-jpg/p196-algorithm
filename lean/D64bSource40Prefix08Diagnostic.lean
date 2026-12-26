import P196.N228ClosingPrefix85.Phase46PairExclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

#check "D64B_SOURCE40_BEFORE_001_eleven_twelve_prefix_three"

private theorem eleven_twelve_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::B)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

#check "D64B_SOURCE40_BEFORE_002_eleven_twelve_predecessor_tail"

private theorem eleven_twelve_predecessor_tail
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y z : Nat) (A B : List Nat) (hg : Geometry f)
    (h : Accept f (a::b::A) (x::y::z::B)) :
    ∃ c C, A=c::C := by
  have hn := accepted_length f (a::b::A) (x::y::z::B) hg h
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons c C => exact ⟨c,C,rfl⟩

#check "D64B_SOURCE40_BEFORE_003_eleven_twelve_phase48_third_lower"

private theorem eleven_twelve_phase48_third_lower
    (a b v w : Nat) (A B : List Nat)
    (h48 : Accept closing48 (a::b::v::A) (5::6::w::B))
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12))) :
    2≤w := by
  have hv : v≤18 := h48.1 v (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (v+exitCarry A.reverse 1)/10=0 ∨
      (v+exitCarry A.reverse 1)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing48 a b v 5 6 w A B rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq
    all_goals
      simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
      omega
  · rcases hb with rfl|rfl
    all_goals rcases hq with hq|hq
    all_goals
      simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
      omega

#check "D64B_SOURCE40_BEFORE_004_eleven_twelve_phase49_third"

private theorem eleven_twelve_phase49_third
    (w c : Nat) (B C : List Nat)
    (h49 : Accept closing49 (5::6::w::B) (11::12::c::C))
    (hB : exitCarry (w::B).reverse 0=0) :
    c=2*w+exitCarry B.reverse 0 := by
  have hq : (w+exitCarry B.reverse 0)/10=0 := by
    simpa only [high_cons] using hB
  have hp := eleven_twelve_prefix_three closing49 5 6 w 11 12 c B C rfl h49
  have hd := congrArg (List.drop 2) hp
  have he : w%10+(w+exitCarry B.reverse 0)%10=c := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,hq] using hd
  have hsmall : w+exitCarry B.reverse 0<10 := by omega
  have hw : w<10 := by omega
  rw [Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hsmall] at he
  omega

#check "D64B_SOURCE40_BEFORE_005_eleven_twelve_phase50_third"

private theorem eleven_twelve_phase50_third
    (c g : Nat) (C D : List Nat)
    (h50 : Accept closing50 (11::12::c::C) (3::5::g::D)) :
    (c+1)%10+2+(c+exitCarry C.reverse 1)/10=g := by
  have hc : c≤18 := h50.1 c (by simp)
  have bC : bounded C := fun x hx => h50.1 x (by simp [hx])
  have hk : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry C.reverse 1)/10=0 ∨
      (c+exitCarry C.reverse 1)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing50 11 12 c 3 5 g C D rfl h50
  have hd := congrArg (List.drop 2) hp
  rcases hq with hq|hq
  all_goals simpa [prefixFrame,closing50,digits,exitCarry,hq,Nat.add_assoc] using hd

#check "D64B_SOURCE40_BEFORE_006_eleven_twelve_phase51_third"

private theorem eleven_twelve_phase51_third
    (g u : Nat) (D E : List Nat)
    (h51 : Accept closing51 (3::5::g::D) (6::10::u::E))
    (hD : exitCarry (g::D).reverse 0=0) :
    g%10+(g+exitCarry D.reverse 0)%10=u := by
  have hq : (g+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hD
  have hp := eleven_twelve_prefix_three closing51 3 5 g 6 10 u D E rfl h51
  have hd := congrArg (List.drop 2) hp
  simpa [prefixFrame,closing51,digits,exitCarry,hq] using hd

#check "D64B_SOURCE40_BEFORE_007_eleven_twelve_phase52_third"

private theorem eleven_twelve_phase52_third
    (u z : Nat) (E F : List Nat)
    (h52 : Accept closing52 (6::10::u::E) (9::7::z::F)) :
    (u+1)%10+(u+exitCarry E.reverse 0)/10=z := by
  have hu : u≤18 := h52.1 u (by simp)
  have bE : bounded E := fun x hx => h52.1 x (by simp [hx])
  have hk : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have hq : (u+exitCarry E.reverse 0)/10=0 ∨
      (u+exitCarry E.reverse 0)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing52 6 10 u 9 7 z E F rfl h52
  have hd := congrArg (List.drop 2) hp
  rcases hq with hq|hq
  all_goals simpa [prefixFrame,closing52,digits,exitCarry,hq] using hd

#check "D64B_SOURCE40_BEFORE_008_eleven_twelve_third_scalar"

private theorem eleven_twelve_third_scalar
    (c g u z k l m : Nat)
    (hcmin : 4≤c) (hc : c≤18) (hu : u≤18)
    (hk : k≤1) (hl : l≤1) (hm : m≤1)
    (hG : (g+l)/10=0)
    (h50 : (c+1)%10+2+(c+k)/10=g)
    (h51 : g%10+(g+l)%10=u)
    (h52 : (u+1)%10+(u+m)/10=z)
    (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8) :
    (c=4 ∧ g=7 ∧ u=15 ∧ z=7 ∧ l=1) ∨
    (c=5 ∧ g=8 ∧ u=16 ∧ z=8 ∧ l=0) ∨
    (c=9 ∧ k=1 ∧ g=3 ∧
      ((u=6 ∧ z=7 ∧ l=0) ∨ (u=7 ∧ z=8 ∧ l=1))) ∨
    (c=11 ∧ g=5 ∧ u=11 ∧ z=3 ∧ l=1) ∨
    (c=12 ∧ g=6 ∧ u=12 ∧ z=4 ∧ l=0) ∨
    (c=13 ∧ g=7 ∧ u=15 ∧ z=7 ∧ l=1) ∨
    (c=14 ∧ g=8 ∧ u=16 ∧ z=8 ∧ l=0) := by
  have hc_cases : c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 ∨ c=9 ∨ c=10 ∨
      c=11 ∨ c=12 ∨ c=13 ∨ c=14 ∨ c=15 ∨ c=16 ∨ c=17 ∨ c=18 := by omega
  have hk_cases : k=0 ∨ k=1 := by omega
  have hl_cases : l=0 ∨ l=1 := by omega
  have hm_cases : m=0 ∨ m=1 := by omega
  rcases hc_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals rcases hk_cases with rfl|rfl
  all_goals simp at h50
  all_goals subst g
  all_goals rcases hl_cases with rfl|rfl
  all_goals simp at hG h51
  all_goals subst u
  all_goals rcases hm_cases with rfl|rfl
  all_goals simp at h52
  all_goals subst z
  all_goals simp_all


#check "D64B_SOURCE40_PREFIX08_COMPLETE"

end N228ClosingPrefix85
