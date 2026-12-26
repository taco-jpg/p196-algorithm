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


#check "D64B_SOURCE40_BEFORE_009_phases48_to52_prefix1112_third_cases"

/-- Five complete actual edges restrict the third phase50 coefficient
and retain its correlated phase51/52/53 coefficients and suffix carries.
Only the bounded scalar arithmetic is split into cases; the final tail length stays arbitrary. -/
theorem phases48_to52_prefix1112_third_cases
    (a b v w c g u z : Nat) (A B C D E F : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8)
    (h48 : Accept closing48 (a::b::v::A) (5::6::w::B))
    (h49 : Accept closing49 (5::6::w::B) (11::12::c::C))
    (h50 : Accept closing50 (11::12::c::C) (3::5::g::D))
    (h51 : Accept closing51 (3::5::g::D) (6::10::u::E))
    (h52 : Accept closing52 (6::10::u::E) (9::7::z::F))
    (hB : exitCarry (w::B).reverse 0=0)
    (hD : exitCarry (g::D).reverse 0=0) :
    2≤w ∧ c=2*w+exitCarry B.reverse 0 ∧ 4≤c ∧
    ((c=4 ∧ g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1) ∨
     (c=5 ∧ g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0) ∨
     (c=9 ∧ exitCarry C.reverse 1=1 ∧ g=3 ∧
       ((u=6 ∧ z=7 ∧ exitCarry D.reverse 0=0) ∨
        (u=7 ∧ z=8 ∧ exitCarry D.reverse 0=1))) ∨
     (c=11 ∧ g=5 ∧ u=11 ∧ z=3 ∧ exitCarry D.reverse 0=1) ∨
     (c=12 ∧ g=6 ∧ u=12 ∧ z=4 ∧ exitCarry D.reverse 0=0) ∨
     (c=13 ∧ g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1) ∨
     (c=14 ∧ g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0)) := by
  have hw := eleven_twelve_phase48_third_lower a b v w A B h48 hab
  have hcw := eleven_twelve_phase49_third w c B C h49 hB
  have hcmin : 4≤c := by omega
  have hc : c≤18 := h50.1 c (by simp)
  have hu : u≤18 := h52.1 u (by simp)
  have bC : bounded C := fun x hx => h50.1 x (by simp [hx])
  have bD : bounded D := fun x hx => h51.1 x (by simp [hx])
  have bE : bounded E := fun x hx => h52.1 x (by simp [hx])
  have hk : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have hl : exitCarry D.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
  have hm : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have hG : (g+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hD
  exact ⟨hw,hcw,hcmin,eleven_twelve_third_scalar c g u z
    (exitCarry C.reverse 1) (exitCarry D.reverse 0) (exitCarry E.reverse 0)
    hcmin hc hu hk hl hm hG
    (eleven_twelve_phase50_third c g C D h50)
    (eleven_twelve_phase51_third g u D E h51 hD)
    (eleven_twelve_phase52_third u z E F h52) hz⟩

#check "D64B_SOURCE40_BEFORE_010_first228_phase59_prefix911_prefix1112_third_cases"

/-- On the original phase59 prefix9,11 route, a phase50 prefix11,12
has one of seven third coefficients4,5,9,11,12,13,14. The complete
five-edge chain, all six tails, the actual reverse carries and the
phase53 forward exit0 remain correlated on each original Fin3 lap. -/
theorem first228_phase59_prefix911_prefix1112_third_cases
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T H : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::H) :
    ∃ a b v w c g u z A B C D E F,
      bounded A ∧ bounded B ∧ bounded C ∧
      bounded D ∧ bounded E ∧ bounded F ∧
      Q ((76*k.val+200)%228)=a::b::v::A ∧
      Q ((76*k.val+201)%228)=5::6::w::B ∧
      Q ((76*k.val+202)%228)=11::12::c::C ∧
      Q ((76*k.val+203)%228)=3::5::g::D ∧
      Q ((76*k.val+204)%228)=6::10::u::E ∧
      Q ((76*k.val+205)%228)=9::7::z::F ∧ H=c::C ∧
      ((a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12))) ∧
      exitCarry (w::B).reverse 0=0 ∧
      exitCarry (g::D).reverse 0=0 ∧ exitCarry F 0=0 ∧
      (((z=3 ∨ z=4) ∧ exitCarry F.reverse 0=0) ∨
       ((z=7 ∨ z=8) ∧ exitCarry F.reverse 0=1)) ∧
      Accept closing48 (a::b::v::A) (5::6::w::B) ∧
      Accept closing49 (5::6::w::B) (11::12::c::C) ∧
      Accept closing50 (11::12::c::C) (3::5::g::D) ∧
      Accept closing51 (3::5::g::D) (6::10::u::E) ∧
      Accept closing52 (6::10::u::E) (9::7::z::F) ∧
      2≤w ∧ c=2*w+exitCarry B.reverse 0 ∧ 4≤c ∧
      ((c=4 ∧ g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1) ∨
       (c=5 ∧ g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0) ∨
       (c=9 ∧ exitCarry C.reverse 1=1 ∧ g=3 ∧
         ((u=6 ∧ z=7 ∧ exitCarry D.reverse 0=0) ∨
          (u=7 ∧ z=8 ∧ exitCarry D.reverse 0=1))) ∨
       (c=11 ∧ g=5 ∧ u=11 ∧ z=3 ∧ exitCarry D.reverse 0=1) ∨
       (c=12 ∧ g=6 ∧ u=12 ∧ z=4 ∧ exitCarry D.reverse 0=0) ∨
       (c=13 ∧ g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1) ∨
       (c=14 ∧ g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0)) := by
  obtain ⟨u55,v54,z,J,F,bJ,bF,h55,h54,h53,h53cases,h53rest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  have hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8 := by omega
  have hFcarry :
      ((z=3 ∨ z=4) ∧ exitCarry F.reverse 0=0) ∨
      ((z=7 ∨ z=8) ∧ exitCarry F.reverse 0=1) := by omega
  obtain ⟨E0,D0,H0,a0,b0,bE0,bD0,bH0,hword,hfuture⟩ :=
    first228_phase53_prefix97_phase50_sources Q h k (z::F) h53
  have hab0 : a0=11 ∧ b0=12 := by
    have hw := hword.symm.trans h50word
    simp only [List.cons.injEq] at hw
    exact ⟨hw.1,hw.2.1⟩
  rcases hfuture with ⟨h52word,h51word,hDcarry,ha0,hb0⟩|
      ⟨h52word,h51word,hcarry,ha0,hb0⟩|⟨h52word,h51word,hcarry,hpair⟩
  · obtain ⟨a,b,c49,d49,A0,B0,bA0,bB0,h48word,h49word,e48,e49,hpast⟩ :=
      first228_phase50_remaining_earlier_sources Q h k H 11 12 h50word
        (Or.inl ⟨rfl,rfl⟩)
    rcases hpast with ⟨hx,hy,rfl,rfl,hBcarry,hab⟩|hother|hother
    · let s : Nat := (76*k.val+202)%228
      have hk : k.val<3 := k.isLt
      have hs : s<228 := Nat.mod_lt _ (by decide)
      have hs1 : s+1<228 := by dsimp [s]; omega
      have hs2 : s+2<228 := by dsimp [s]; omega
      have hs3 : s+3<228 := by dsimp [s]; omega
      have hm0 : s%76=50 := by dsimp [s]; omega
      have hm1 : (s+1)%76=51 := by dsimp [s]; omega
      have hm2 : (s+2)%76=52 := by dsimp [s]; omega
      have hr1 : (76*k.val+203)%228=s+1 := by dsimp [s]; omega
      have hr2 : (76*k.val+204)%228=s+2 := by dsimp [s]; omega
      have hr3 : (76*k.val+205)%228=s+3 := by dsimp [s]; omega
      have hn1 : s+1+1=s+2 := by omega
      have hn2 : s+2+1=s+3 := by omega
      have hl := (literal_first228_iff_original Q).mpr h
      have he50 : Accept closing50 (Q s) (Q (s+1)) := by
        simpa only [hm0,table50,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
          using hl s hs
      have he51 : Accept closing51 (Q (s+1)) (Q (s+2)) := by
        simpa only [hm1,table51,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
          using hl (s+1) hs1
      have he52 : Accept closing52 (Q (s+2)) (Q (s+3)) := by
        simpa only [hm2,table52,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
          using hl (s+2) hs2
      have ht50 : Q s=11::12::H := by simpa only [s] using h50word
      have ht51 : Q (s+1)=3::5::D0 := by simpa only [hr1] using h51word
      have ht52 : Q (s+2)=6::10::E0 := by simpa only [hr2] using h52word
      have ht53 : Q (s+3)=9::7::z::F := by simpa only [hr3] using h53
      have e50 : Accept closing50 (11::12::H) (3::5::D0) := by
        simpa only [ht50,ht51] using he50
      have e51 : Accept closing51 (3::5::D0) (6::10::E0) := by
        simpa only [ht51,ht52] using he51
      have e52 : Accept closing52 (6::10::E0) (9::7::z::F) := by
        simpa only [ht52,ht53] using he52
      obtain ⟨u,E,rfl⟩ := eleven_twelve_predecessor_tail
        closing52 6 10 9 7 z E0 F (by decide) e52
      obtain ⟨g,D,rfl⟩ := eleven_twelve_predecessor_tail
        closing51 3 5 6 10 u D0 E (by decide) e51
      obtain ⟨c,C,rfl⟩ := eleven_twelve_predecessor_tail
        closing50 11 12 3 5 g H D (by decide) e50
      obtain ⟨w,B,rfl⟩ := eleven_twelve_predecessor_tail
        closing49 5 6 11 12 c B0 C (by decide) e49
      obtain ⟨v,A,rfl⟩ := eleven_twelve_predecessor_tail
        closing48 a b 5 6 w A0 B (by decide) e48
      have bA : bounded A := fun x hx => e48.1 x (by simp [hx])
      have bB : bounded B := fun x hx => e49.1 x (by simp [hx])
      have bC : bounded C := fun x hx => e50.1 x (by simp [hx])
      have bD : bounded D := fun x hx => e51.1 x (by simp [hx])
      have bE : bounded E := fun x hx => e52.1 x (by simp [hx])
      have hcases := phases48_to52_prefix1112_third_cases
        a b v w c g u z A B C D E F hab hz e48 e49 e50 e51 e52
        hBcarry hDcarry
      exact ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
        h48word,h49word,h50word,h51word,h52word,h53,rfl,hab,
        hBcarry,hDcarry,h53rest.1,hFcarry,e48,e49,e50,e51,e52,
        hcases.1,hcases.2.1,hcases.2.2.1,hcases.2.2.2⟩
    · omega
    · omega
  · omega
  · omega

#print axioms phases48_to52_prefix1112_third_cases
#print axioms first228_phase59_prefix911_prefix1112_third_cases

/-! The finite-tail obstruction below is a new exclusion beyond the
scalar third-coefficient list. The shifted-nine induction is an exact
name-only copy of the accepted Phase38ZeroTail helper. -/
open N152CarrySeparation.NeutralEvenBarrier

#check "D64B_SOURCE40_BEFORE_011_eleven_twelve_shifted_nine_tail"

private theorem eleven_twelve_shifted_nine_tail (A T : List Nat) (L z : Nat)
    (hlen : T.length=A.length)
    (hA : exitCarry A.reverse 1=0)
    (hw : window A 1 1 [L] [9] []=T++[z]) :
    exitCarry T.reverse 0≠0 := by
  induction A generalizing T with
  | nil => simp [exitCarry] at hA
  | cons a A ih =>
    cases T with
    | nil => simp at hlen
    | cons t T =>
      rw [high_cons] at hA
      rw [window_cons] at hw
      simp only [List.cons_append,List.cons.injEq] at hw
      have hfirst := hw.1
      have hrest := hw.2
      have hlen' : T.length=A.length := by simpa using hlen
      intro hz
      rw [high_cons] at hz
      by_cases ha9 : a=9
      · subst a
        have hh : exitCarry A.reverse 1=0 := by omega
        have ht : t=9 := by simpa using hfirst.symm
        have htzero : exitCarry T.reverse 0=0 := by omega
        have hw' : window A 1 1 [L] [9] []=T++[z] := by
          simpa [hh] using hrest
        exact ih T hlen' hh hw' htzero
      · have ha8 : a≤8 := by omega
        have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hfirst
        omega

#check "D64B_SOURCE40_BEFORE_012_eleven_twelve_closing48_exact"

private theorem eleven_twelve_closing48_exact (Q Z : List Nat) :
    Accept closing48 Q Z ↔ bounded Q ∧
      window Q 1 1 [exitCarry Q 1] [1+exitCarry Q.reverse 1] []=Z++[5] := by
  by_cases b : bounded Q
  · have l := exit_bound Q 1 (by decide) b
    have h := exit_bound Q.reverse 1 (by decide)
      (by simpa [bounded] using b)
    have ll : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    have hh : exitCarry Q.reverse 1=0 ∨ exitCarry Q.reverse 1=1 := by omega
    rcases ll with l|l
    all_goals rcases hh with h|h
    all_goals simp [Accept,frameWindow,closing48,b,l,h]
  · simp [Accept,b]

#check "D64B_SOURCE40_BEFORE_013_eleven_twelve_phase48_third_two_data"

private theorem eleven_twelve_phase48_third_two_data
    (a b v : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::2::B)) :
    b=12 ∧ v=9 ∧ exitCarry A.reverse 1=0 := by
  have hv : v≤18 := h48.1 v (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (v+exitCarry A.reverse 1)/10=0 ∨
      (v+exitCarry A.reverse 1)/10=1 := by omega
  have hl : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
  have hdec := Nat.mod_add_div (v+1) 10
  have hp := eleven_twelve_prefix_three closing48 a b v 5 6 2 A B rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq <;> rcases hl with hl|hl
    all_goals rw [hl] at hdec
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hq with hq|hq <;> rcases hl with hl|hl
    all_goals rw [hl] at hdec
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_014_phase48_prefix562_tail_nonzero"

/-- At the exact third output2, the complete phase48 tail is a shifted9.
Its actual reverse carry cannot vanish at any finite tail length. -/
theorem phase48_prefix562_tail_nonzero
    (a b v : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::2::B)) :
    exitCarry B.reverse 0≠0 := by
  obtain ⟨rfl,rfl,hA⟩ :=
    eleven_twelve_phase48_third_two_data a b v A B hab h48
  have ha : a=3 ∨ a=12 := by omega
  have hlen : B.length=A.length := by
    have hn := accepted_length closing48 (a::12::9::A) (5::6::2::B)
      (by decide) h48
    simpa using hn
  have hw := ((eleven_twelve_closing48_exact (a::12::9::A)
    (5::6::2::B)).mp h48).2
  have hdrop := congrArg (List.drop 3) hw
  have htail : window A 1 1 [exitCarry A 1] [9] []=B++[5] := by
    rcases ha with rfl|rfl
    all_goals simpa [window_cons,high_cons,hA,exitCarry] using hdrop
  exact eleven_twelve_shifted_nine_tail A B (exitCarry A 1) 5 hlen hA htail

#check "D64B_SOURCE40_BEFORE_015_phases48_49_no_prefix11124"

/-- The actual phase49 third output4 would force the preceding tail carry0,
contradicting the complete shifted-nine phase48 tail. -/
theorem phases48_49_no_prefix11124
    (a b : Nat) (A B C : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::A) (5::6::B))
    (h49 : Accept closing49 (5::6::B) (11::12::4::C))
    (hB : exitCarry B.reverse 0=0) : False := by
  obtain ⟨w,B0,rfl⟩ := eleven_twelve_predecessor_tail
    closing49 5 6 11 12 4 B C (by decide) h49
  obtain ⟨v,A0,rfl⟩ := eleven_twelve_predecessor_tail
    closing48 a b 5 6 w A B0 (by decide) h48
  have bB0 : bounded B0 := fun x hx => h49.1 x (by simp [hx])
  have hk : exitCarry B0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB0 x (List.mem_reverse.mp hx))
  have he := eleven_twelve_phase49_third w 4 B0 C h49 hB
  have hkeep : w=2 ∧ exitCarry B0.reverse 0=0 := by omega
  obtain ⟨rfl,hzero⟩ := hkeep
  exact phase48_prefix562_tail_nonzero a b v A0 B0 hab h48 hzero

#check "D64B_SOURCE40_BEFORE_016_first228_phase50_no_prefix11124"

/-- Every original Fin3 lap excludes phase50 prefix11,12,4.
The phase59 route is not assumed by this stronger finite-tail exclusion. -/
theorem first228_phase50_no_prefix11124
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+202)%228)≠11::12::4::T := by
  intro h50
  obtain ⟨a,b,c,d,A,B,bA,bB,h48word,h49word,e48,e49,hcases⟩ :=
    first228_phase50_remaining_earlier_sources Q h k (4::T) 11 12 h50
      (Or.inl ⟨rfl,rfl⟩)
  rcases hcases with ⟨hx,hy,rfl,rfl,hcarry,hab⟩|hbad|hbad
  · exact phases48_49_no_prefix11124 a b A B T hab e48 e49 hcarry
  · omega
  · omega

#print axioms phase48_prefix562_tail_nonzero
#print axioms phases48_49_no_prefix11124
#print axioms first228_phase50_no_prefix11124

/-! A second full-tail restriction excludes third coefficient9 on the
original phase59 route. All compared fourth cells belong to the same
five consecutive physical edges. -/

#check "D64B_SOURCE40_BEFORE_017_eleven_twelve_prefix_four"

private theorem eleven_twelve_prefix_four
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z w : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::A) (x::y::z::w::B)) :
    prefixFrame f [a,b,c,d] (exitCarry A.reverse f.highIn)=[x,y,z,w] := by
  have hp := take_window_prefix f [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d]++A)=f.targetLeft++(x::y::z::w::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

#check "D64B_SOURCE40_BEFORE_018_eleven_twelve_three_cell_predecessor_tail"

private theorem eleven_twelve_three_cell_predecessor_tail
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z w : Nat) (A B : List Nat) (hg : Geometry f)
    (h : Accept f (a::b::c::A) (x::y::z::w::B)) :
    ∃ d D, A=d::D := by
  have hn := accepted_length f (a::b::c::A) (x::y::z::w::B) hg h
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons d D => exact ⟨d,D,rfl⟩

#check "D64B_SOURCE40_BEFORE_019_eleven_twelve_phase48_third_four_data"

private theorem eleven_twelve_phase48_third_four_data
    (a b v : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::4::B)) :
    v=1 ∨ v=10 := by
  have hv : v≤18 := h48.1 v (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (v+exitCarry A.reverse 1)/10=0 ∨
      (v+exitCarry A.reverse 1)/10=1 := by omega
  have hl : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
  have hr : v/10=0 ∨ v/10=1 := by omega
  have hdec := Nat.mod_add_div (v+1) 10
  have hdec0 := Nat.mod_add_div v 10
  have hp := eleven_twelve_prefix_three closing48 a b v 5 6 4 A B rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq <;> rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hdec
    all_goals rw [hr] at hdec0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hq with hq|hq <;> rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hdec
    all_goals rw [hr] at hdec0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_020_eleven_twelve_phase48_fourth_small"

private theorem eleven_twelve_phase48_fourth_small
    (a b v a4 b4 : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::a4::A) (5::6::4::b4::B)) :
    b4≤11 := by
  have hv := eleven_twelve_phase48_third_four_data a b v
    (a4::A) (b4::B) hab h48
  have ha4 : a4≤18 := h48.1 a4 (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a4+exitCarry A.reverse 1)/10=0 ∨
      (a4+exitCarry A.reverse 1)/10=1 := by omega
  have hm0 : a4%10<10 := Nat.mod_lt _ (by decide)
  have hm1 : (a4+1)%10<10 := Nat.mod_lt _ (by decide)
  have hp := eleven_twelve_prefix_four closing48
    a b v a4 5 6 4 b4 A B rfl h48
  have hd := congrArg (List.drop 3) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hv with rfl|rfl <;> rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hv with rfl|rfl <;> rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_021_phases48_to52_no_prefix11129"

/-- The third-coefficient9 branch is incompatible with its actual five
edges. Fourth-cell comparisons force phase49 and50 fourth cells9,
phase51 fourth cell0, phase52 fourth cell at most1 and phase53 fourth
cell at most7, contradicting the actual final high carry1. -/
theorem phases48_to52_no_prefix11129
    (a b v u z : Nat) (A B C D E F : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::4::B))
    (h49 : Accept closing49 (5::6::4::B) (11::12::9::C))
    (h50 : Accept closing50 (11::12::9::C) (3::5::3::D))
    (h51 : Accept closing51 (3::5::3::D) (6::10::u::E))
    (h52 : Accept closing52 (6::10::u::E) (9::7::z::F))
    (bF : bounded F)
    (hB : exitCarry B.reverse 0=1)
    (hC : exitCarry C.reverse 1=1)
    (huz : (u=6 ∧ z=7 ∧ exitCarry D.reverse 0=0) ∨
      (u=7 ∧ z=8 ∧ exitCarry D.reverse 0=1))
    (hF : exitCarry F.reverse 0=1) : False := by
  obtain ⟨f4,F0,rfl⟩ : ∃ f4 F0, F=f4::F0 := by
    cases F with
    | nil => simp [exitCarry] at hF
    | cons f4 F0 => exact ⟨f4,F0,rfl⟩
  obtain ⟨e4,E0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing52 6 10 u 9 7 z f4 E F0 (by decide) h52
  obtain ⟨d4,D0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing51 3 5 3 6 10 u e4 D E0 (by decide) h51
  obtain ⟨c4,C0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing50 11 12 9 3 5 3 d4 C D0 (by decide) h50
  obtain ⟨b4,B0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing49 5 6 4 11 12 9 c4 B C0 (by decide) h49
  obtain ⟨a4,A0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing48 a b v 5 6 4 b4 A B0 (by decide) h48
  have hb4 := eleven_twelve_phase48_fourth_small a b v a4 b4 A0 B0 hab h48
  have bB0 : bounded B0 := fun x hx => h49.1 x (by simp [hx])
  have bC0 : bounded C0 := fun x hx => h50.1 x (by simp [hx])
  have bD0 : bounded D0 := fun x hx => h51.1 x (by simp [hx])
  have bE0 : bounded E0 := fun x hx => h52.1 x (by simp [hx])
  have bF0 : bounded F0 := fun x hx => bF x (by simp [hx])
  have hkB : exitCarry B0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB0 x (List.mem_reverse.mp hx))
  have hkC : exitCarry C0.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC0 x (List.mem_reverse.mp hx))
  have hkD : exitCarry D0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD0 x (List.mem_reverse.mp hx))
  have hkE : exitCarry E0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE0 x (List.mem_reverse.mp hx))
  have hkF : exitCarry F0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF0 x (List.mem_reverse.mp hx))
  have hqB : (b4+exitCarry B0.reverse 0)/10=1 := by
    simpa only [high_cons] using hB
  have hqC : (c4+exitCarry C0.reverse 1)/10=1 := by
    simpa only [high_cons] using hC
  have hp49 := eleven_twelve_prefix_four closing49
    5 6 4 b4 11 12 9 c4 B0 C0 rfl h49
  have hd49 := congrArg (List.drop 3) hp49
  have hc4 : b4%10+(b4+exitCarry B0.reverse 0)%10=c4 := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,hqB] using hd49
  have hbq : b4/10=0 ∨ b4/10=1 := by omega
  have hdb := Nat.mod_add_div b4 10
  have hdk := Nat.mod_add_div (b4+exitCarry B0.reverse 0) 10
  rw [hqB] at hdk
  have hbc : b4=9 ∧ c4=9 := by
    rcases hbq with hbq|hbq
    all_goals rw [hbq] at hdb
    all_goals omega
  obtain ⟨rfl,rfl⟩ := hbc
  have hkc1 : exitCarry C0.reverse 1=1 := by omega
  have hp50 := eleven_twelve_prefix_four closing50
    11 12 9 9 3 5 3 d4 C0 D0 rfl h50
  have hd50 := congrArg (List.drop 3) hp50
  have hd0 : d4=0 := by
    simpa [prefixFrame,closing50,digits,exitCarry,hkc1] using hd50.symm
  obtain rfl := hd0
  have hDzero : exitCarry (0::D0).reverse 0=0 := by
    rw [high_cons]
    omega
  have hkeep : u=6 ∧ z=7 := by omega
  obtain ⟨rfl,rfl⟩ := hkeep
  have hp51 := eleven_twelve_prefix_four closing51
    3 5 3 0 6 10 6 e4 D0 E0 rfl h51
  have hd51 := congrArg (List.drop 3) hp51
  have hqD : exitCarry D0.reverse 0/10=0 := by omega
  have hmD : exitCarry D0.reverse 0%10=exitCarry D0.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have he : e4=exitCarry D0.reverse 0 := by
    simpa [prefixFrame,closing51,digits,exitCarry,hqD,hmD] using hd51.symm
  have he1 : e4≤1 := by omega
  have hqE : (e4+exitCarry E0.reverse 0)/10=0 := by omega
  have hmE : e4%10=e4 := Nat.mod_eq_of_lt (by omega)
  have hp52 := eleven_twelve_prefix_four closing52
    6 10 6 e4 9 7 7 f4 E0 F0 rfl h52
  have hd52 := congrArg (List.drop 3) hp52
  have hf : e4+6=f4 := by
    simpa [prefixFrame,closing52,digits,exitCarry,hqE,hmE] using hd52
  have hsmall : f4≤7 := by omega
  have hqF : (f4+exitCarry F0.reverse 0)/10=1 := by
    simpa only [high_cons] using hF
  omega

#check "D64B_SOURCE40_BEFORE_022_first228_phase59_prefix911_no_phase50_prefix11129"

/-- The original phase59 prefix9,11 route excludes phase50 prefix11,12,9
on each of its three independent laps, with no tail-length premise. -/
theorem first228_phase59_prefix911_no_phase50_prefix11129
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    Q ((76*k.val+202)%228)≠11::12::9::R := by
  intro h50
  obtain ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
      h48word,h49word,h50word,h51word,h52word,h53word,hR,hab,
      hBcarry,hDcarry,hFlow,hFcase,e48,e49,e50,e51,e52,
      hwmin,hcw,hcmin,hcases⟩ :=
    first228_phase59_prefix911_prefix1112_third_cases Q h k T (9::R) h59 h50
  have hc9 : c=9 := by
    simp only [List.cons.injEq] at hR
    exact hR.1.symm
  obtain rfl := hc9
  have h9 : g=3 ∧ exitCarry C.reverse 1=1 ∧
      ((u=6 ∧ z=7 ∧ exitCarry D.reverse 0=0) ∨
       (u=7 ∧ z=8 ∧ exitCarry D.reverse 0=1)) := by omega
  obtain ⟨rfl,hCcarry,huz⟩ := h9
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have h4 : w=4 ∧ exitCarry B.reverse 0=1 := by omega
  obtain ⟨rfl,hBhigh⟩ := h4
  have hFhigh : exitCarry F.reverse 0=1 := by omega
  exact phases48_to52_no_prefix11129 a b v u z A B C D E F hab
    e48 e49 e50 e51 e52 bF hBhigh hCcarry huz hFhigh

#print axioms phases48_to52_no_prefix11129
#print axioms first228_phase59_prefix911_no_phase50_prefix11129

/-! The coefficient11 branch is removed by three complete actual edges;
the prior22 declarations and their audits remain unchanged. -/

#check "D64B_SOURCE40_BEFORE_023_eleven_twelve_phase48_third_five_data"

private theorem eleven_twelve_phase48_third_five_data
    (a b v : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::5::B)) :
    v=2 ∨ v=11 := by
  have hv : v≤18 := h48.1 v (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (v+exitCarry A.reverse 1)/10=0 ∨
      (v+exitCarry A.reverse 1)/10=1 := by omega
  have hl : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
  have hr : v/10=0 ∨ v/10=1 := by omega
  have hdec := Nat.mod_add_div (v+1) 10
  have hdec0 := Nat.mod_add_div v 10
  have hp := eleven_twelve_prefix_three closing48 a b v 5 6 5 A B rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq <;> rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hdec
    all_goals rw [hr] at hdec0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hq with hq|hq <;> rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hdec
    all_goals rw [hr] at hdec0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_024_eleven_twelve_phase48_fourth_twelve"

private theorem eleven_twelve_phase48_fourth_twelve
    (a b v a4 b4 : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::a4::A) (5::6::5::b4::B)) :
    b4≤12 := by
  have hv := eleven_twelve_phase48_third_five_data a b v
    (a4::A) (b4::B) hab h48
  have ha4 : a4≤18 := h48.1 a4 (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a4+exitCarry A.reverse 1)/10=0 ∨
      (a4+exitCarry A.reverse 1)/10=1 := by omega
  have hm0 : a4%10<10 := Nat.mod_lt _ (by decide)
  have hm1 : (a4+1)%10<10 := Nat.mod_lt _ (by decide)
  have hp := eleven_twelve_prefix_four closing48
    a b v a4 5 6 5 b4 A B rfl h48
  have hd := congrArg (List.drop 3) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hv with rfl|rfl <;> rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hv with rfl|rfl <;> rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_025_phases48_to50_no_prefix111211"

/-- The third-coefficient11 branch cannot satisfy the three complete
phase48/49/50 edges. The first fourth output is at most12, the next is9
or at most5, and the third is at most7 despite its required high carry1. -/
theorem phases48_to50_no_prefix111211
    (a b v : Nat) (A B C D : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::5::B))
    (h49 : Accept closing49 (5::6::5::B) (11::12::11::C))
    (h50 : Accept closing50 (11::12::11::C) (3::5::5::D))
    (bD : bounded D)
    (hB : exitCarry B.reverse 0=1)
    (hD : exitCarry D.reverse 0=1) : False := by
  obtain ⟨d4,D0,rfl⟩ : ∃ d4 D0, D=d4::D0 := by
    cases D with
    | nil => simp [exitCarry] at hD
    | cons d4 D0 => exact ⟨d4,D0,rfl⟩
  obtain ⟨c4,C0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing50 11 12 11 3 5 5 d4 C D0 (by decide) h50
  obtain ⟨b4,B0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing49 5 6 5 11 12 11 c4 B C0 (by decide) h49
  obtain ⟨a4,A0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing48 a b v 5 6 5 b4 A B0 (by decide) h48
  have hb4 := eleven_twelve_phase48_fourth_twelve a b v a4 b4 A0 B0 hab h48
  have bB0 : bounded B0 := fun x hx => h49.1 x (by simp [hx])
  have bC0 : bounded C0 := fun x hx => h50.1 x (by simp [hx])
  have bD0 : bounded D0 := fun x hx => bD x (by simp [hx])
  have hkB : exitCarry B0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB0 x (List.mem_reverse.mp hx))
  have hkC : exitCarry C0.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC0 x (List.mem_reverse.mp hx))
  have hkD : exitCarry D0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD0 x (List.mem_reverse.mp hx))
  have hqB : (b4+exitCarry B0.reverse 0)/10=1 := by
    simpa only [high_cons] using hB
  have hp49 := eleven_twelve_prefix_four closing49
    5 6 5 b4 11 12 11 c4 B0 C0 rfl h49
  have hd49 := congrArg (List.drop 3) hp49
  have hc4 : b4%10+(b4+exitCarry B0.reverse 0)%10=c4 := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,hqB] using hd49
  have hbq : b4/10=0 ∨ b4/10=1 := by omega
  have hdb := Nat.mod_add_div b4 10
  have hdk := Nat.mod_add_div (b4+exitCarry B0.reverse 0) 10
  rw [hqB] at hdk
  have hc : c4=9 ∨ c4≤5 := by
    rcases hbq with hbq|hbq
    all_goals rw [hbq] at hdb
    all_goals omega
  have hc9 : c4≤9 := by omega
  have hqC : (c4+exitCarry C0.reverse 1)/10=0 ∨
      (c4+exitCarry C0.reverse 1)/10=1 := by omega
  have hp50 := eleven_twelve_prefix_four closing50
    11 12 11 c4 3 5 5 d4 C0 D0 rfl h50
  have hd50 := congrArg (List.drop 3) hp50
  have hd : (c4+1)%10+1+(c4+exitCarry C0.reverse 1)/10=d4 := by
    rcases hqC with hqC|hqC
    all_goals
      simpa [prefixFrame,closing50,digits,exitCarry,hqC,Nat.add_assoc] using hd50
  have hd7 : d4≤7 := by
    rcases hc with hc|hc
    · simp only [hc,Nat.reduceAdd,Nat.reduceMod] at hd
      omega
    · have hm : (c4+1)%10=c4+1 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hd
      omega
  have hqD : (d4+exitCarry D0.reverse 0)/10=1 := by
    simpa only [high_cons] using hD
  omega

#check "D64B_SOURCE40_BEFORE_026_first228_phase59_prefix911_no_phase50_prefix111211"

/-- Every original lap on the phase59 prefix9,11 route excludes the
phase50 prefix11,12,11, with its physical suffix carries retained. -/
theorem first228_phase59_prefix911_no_phase50_prefix111211
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    Q ((76*k.val+202)%228)≠11::12::11::R := by
  intro h50
  obtain ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
      h48word,h49word,h50word,h51word,h52word,h53word,hR,hab,
      hBcarry,hDcarry,hFlow,hFcase,e48,e49,e50,e51,e52,
      hwmin,hcw,hcmin,hcases⟩ :=
    first228_phase59_prefix911_prefix1112_third_cases Q h k T (11::R) h59 h50
  have hc11 : c=11 := by
    simp only [List.cons.injEq] at hR
    exact hR.1.symm
  obtain rfl := hc11
  have h11 : g=5 ∧ exitCarry D.reverse 0=1 := by omega
  obtain ⟨rfl,hDhigh⟩ := h11
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have h5 : w=5 ∧ exitCarry B.reverse 0=1 := by omega
  obtain ⟨rfl,hBhigh⟩ := h5
  exact phases48_to50_no_prefix111211 a b v A B C D hab
    e48 e49 e50 bD hBhigh hDhigh

#print axioms phases48_to50_no_prefix111211
#print axioms first228_phase59_prefix911_no_phase50_prefix111211

/-! Third coefficient13 is excluded by an arbitrary-length shifted-zero
tail obstruction and the same five complete physical edges. -/

#check "D64B_SOURCE40_BEFORE_027_eleven_twelve_shifted_zero_tail"

private theorem eleven_twelve_shifted_zero_tail (A T : List Nat) (L z : Nat)
    (hlen : T.length=A.length) (bA : bounded A) (bT : bounded T)
    (hA : exitCarry A.reverse 1=1)
    (hw : window A 0 1 [L] [0] []=T++[z]) :
    exitCarry T.reverse 0≠1 := by
  induction A generalizing T with
  | nil =>
    cases T with
    | nil => simp [exitCarry]
    | cons t T => simp at hlen
  | cons a A ih =>
    cases T with
    | nil => simp at hlen
    | cons t T =>
      have ha : a≤18 := bA a (by simp)
      have bA' : bounded A := fun x hx => bA x (by simp [hx])
      have bT' : bounded T := fun x hx => bT x (by simp [hx])
      have hkA : exitCarry A.reverse 1≤1 :=
        exit_bound _ 1 (by decide) (fun x hx => bA' x (List.mem_reverse.mp hx))
      have hkT : exitCarry T.reverse 0≤1 :=
        exit_bound _ 0 (by decide) (fun x hx => bT' x (List.mem_reverse.mp hx))
      rw [high_cons] at hA
      rw [window_cons] at hw
      simp only [List.cons_append,List.cons.injEq] at hw
      have hfirst : a%10=t := by simpa using hw.1
      have hrest := hw.2
      have hlen' : T.length=A.length := by simpa using hlen
      intro hT
      rw [high_cons] at hT
      have hm : a%10<10 := Nat.mod_lt _ (by decide)
      have ht : t=9 ∧ exitCarry T.reverse 0=1 := by omega
      have hq : a/10=0 ∨ a/10=1 := by omega
      have hdec := Nat.mod_add_div a 10
      have ha9 : a=9 := by
        rcases hq with hq|hq
        all_goals rw [hq] at hdec
        all_goals omega
      obtain rfl := ha9
      have hAone : exitCarry A.reverse 1=1 := by omega
      have hw' : window A 0 1 [L] [0] []=T++[z] := by
        simpa [hAone] using hrest
      exact ih T hlen' bA' bT' hAone hw' ht.2

#check "D64B_SOURCE40_BEFORE_028_eleven_twelve_phase48_third_six_data"

private theorem eleven_twelve_phase48_third_six_data
    (a b v : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::6::B)) :
    v=3 ∨ v=12 := by
  have hv : v≤18 := h48.1 v (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (v+exitCarry A.reverse 1)/10=0 ∨
      (v+exitCarry A.reverse 1)/10=1 := by omega
  have hl : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
  have hr : v/10=0 ∨ v/10=1 := by omega
  have hdec := Nat.mod_add_div (v+1) 10
  have hdec0 := Nat.mod_add_div v 10
  have hp := eleven_twelve_prefix_three closing48 a b v 5 6 6 A B rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq <;> rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hdec
    all_goals rw [hr] at hdec0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hq with hq|hq <;> rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hdec
    all_goals rw [hr] at hdec0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_029_eleven_twelve_phase48_six_fourth_data"

private theorem eleven_twelve_phase48_six_fourth_data
    (a b v a4 b4 : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::a4::A) (5::6::6::b4::B)) :
    b4≤13 ∧ (b4=13 → v=3 ∧ a4=9 ∧ exitCarry A.reverse 1=1) := by
  have hv := eleven_twelve_phase48_third_six_data a b v
    (a4::A) (b4::B) hab h48
  have ha4 : a4≤18 := h48.1 a4 (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a4+exitCarry A.reverse 1)/10=0 ∨
      (a4+exitCarry A.reverse 1)/10=1 := by omega
  have hr : a4/10=0 ∨ a4/10=1 := by omega
  have hm0 : a4%10<10 := Nat.mod_lt _ (by decide)
  have hm1 : (a4+1)%10<10 := Nat.mod_lt _ (by decide)
  have hdec := Nat.mod_add_div a4 10
  have hp := eleven_twelve_prefix_four closing48
    a b v a4 5 6 6 b4 A B rfl h48
  have hd := congrArg (List.drop 3) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hv with rfl|rfl <;> rcases hq with hq|hq <;> rcases hr with hr|hr
    all_goals rw [hr] at hdec
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hv with rfl|rfl <;> rcases hq with hq|hq <;> rcases hr with hr|hr
    all_goals rw [hr] at hdec
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_030_eleven_twelve_thirteen_fourth_scalar"

private theorem eleven_twelve_thirteen_fourth_scalar
    (b c d e f k l m n p : Nat)
    (hb : b≤13) (hc : c≤18) (hd : d≤18) (he : e≤18)
    (hk : k≤1) (hl : l≤1) (hm : m≤1) (hn : n≤1) (hp : p≤1)
    (hB : (b+k)/10=1) (hD : (d+m)/10=1) (hF : (f+p)/10=1)
    (h49 : b%10+(b+k)%10=c)
    (h50 : (c+1)%10+3+(c+l)/10=d)
    (h51 : d%10+(d+m)%10=e)
    (h52 : (e+1)%10+5+(e+n)/10=f) :
    b=13 ∧ k=1 := by
  have qb : b/10=0 ∨ b/10=1 := by omega
  have rc : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  have qc : (c+l)/10=0 ∨ (c+l)/10=1 := by omega
  have qd : d/10=0 ∨ d/10=1 := by omega
  have re : (e+1)/10=0 ∨ (e+1)/10=1 := by omega
  have qe : (e+n)/10=0 ∨ (e+n)/10=1 := by omega
  have db := Nat.mod_add_div b 10
  have dbk := Nat.mod_add_div (b+k) 10
  have dc := Nat.mod_add_div (c+1) 10
  have dd := Nat.mod_add_div d 10
  have ddm := Nat.mod_add_div (d+m) 10
  have de := Nat.mod_add_div (e+1) 10
  rw [hB] at dbk
  rw [hD] at ddm
  rcases qb with qb|qb <;> rcases rc with rc|rc <;>
    rcases qc with qc|qc <;> rcases qd with qd|qd <;>
    rcases re with re|re <;> rcases qe with qe|qe
  all_goals rw [qb] at db
  all_goals rw [rc] at dc
  all_goals rw [qd] at dd
  all_goals rw [re] at de
  all_goals rw [qc] at h50
  all_goals rw [qe] at h52
  all_goals omega

#check "D64B_SOURCE40_BEFORE_031_phases48_to52_no_prefix111213"

/-- Third13 would force the phase48 fourth input9 followed by a
shifted-zero tail whose actual target carry is1, contradicting induction. -/
theorem phases48_to52_no_prefix111213
    (a b v : Nat) (A B C D E F : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::6::B))
    (h49 : Accept closing49 (5::6::6::B) (11::12::13::C))
    (h50 : Accept closing50 (11::12::13::C) (3::5::7::D))
    (h51 : Accept closing51 (3::5::7::D) (6::10::15::E))
    (h52 : Accept closing52 (6::10::15::E) (9::7::7::F))
    (bF : bounded F)
    (hB : exitCarry B.reverse 0=1)
    (hD : exitCarry D.reverse 0=1)
    (hF : exitCarry F.reverse 0=1) : False := by
  obtain ⟨f4,F0,rfl⟩ : ∃ f4 F0, F=f4::F0 := by
    cases F with
    | nil => simp [exitCarry] at hF
    | cons f4 F0 => exact ⟨f4,F0,rfl⟩
  obtain ⟨e4,E0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing52 6 10 15 9 7 7 f4 E F0 (by decide) h52
  obtain ⟨d4,D0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing51 3 5 7 6 10 15 e4 D E0 (by decide) h51
  obtain ⟨c4,C0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing50 11 12 13 3 5 7 d4 C D0 (by decide) h50
  obtain ⟨b4,B0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing49 5 6 6 11 12 13 c4 B C0 (by decide) h49
  obtain ⟨a4,A0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing48 a b v 5 6 6 b4 A B0 (by decide) h48
  have hdata := eleven_twelve_phase48_six_fourth_data
    a b v a4 b4 A0 B0 hab h48
  have bA0 : bounded A0 := fun x hx => h48.1 x (by simp [hx])
  have bB0 : bounded B0 := fun x hx => h49.1 x (by simp [hx])
  have bC0 : bounded C0 := fun x hx => h50.1 x (by simp [hx])
  have bD0 : bounded D0 := fun x hx => h51.1 x (by simp [hx])
  have bE0 : bounded E0 := fun x hx => h52.1 x (by simp [hx])
  have bF0 : bounded F0 := fun x hx => bF x (by simp [hx])
  have hc4 : c4≤18 := h50.1 c4 (by simp)
  have hd4 : d4≤18 := h51.1 d4 (by simp)
  have he4 : e4≤18 := h52.1 e4 (by simp)
  have hkB : exitCarry B0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB0 x (List.mem_reverse.mp hx))
  have hkC : exitCarry C0.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC0 x (List.mem_reverse.mp hx))
  have hkD : exitCarry D0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD0 x (List.mem_reverse.mp hx))
  have hkE : exitCarry E0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE0 x (List.mem_reverse.mp hx))
  have hkF : exitCarry F0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF0 x (List.mem_reverse.mp hx))
  have hqB : (b4+exitCarry B0.reverse 0)/10=1 := by
    simpa only [high_cons] using hB
  have hqD : (d4+exitCarry D0.reverse 0)/10=1 := by
    simpa only [high_cons] using hD
  have hqF : (f4+exitCarry F0.reverse 0)/10=1 := by
    simpa only [high_cons] using hF
  have hqC : (c4+exitCarry C0.reverse 1)/10=0 ∨
      (c4+exitCarry C0.reverse 1)/10=1 := by omega
  have hqE : (e4+exitCarry E0.reverse 0)/10=0 ∨
      (e4+exitCarry E0.reverse 0)/10=1 := by omega
  have hp49 := eleven_twelve_prefix_four closing49
    5 6 6 b4 11 12 13 c4 B0 C0 rfl h49
  have hd49 := congrArg (List.drop 3) hp49
  have hc : b4%10+(b4+exitCarry B0.reverse 0)%10=c4 := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,hqB] using hd49
  have hp50 := eleven_twelve_prefix_four closing50
    11 12 13 c4 3 5 7 d4 C0 D0 rfl h50
  have hd50 := congrArg (List.drop 3) hp50
  have hd : (c4+1)%10+3+(c4+exitCarry C0.reverse 1)/10=d4 := by
    rcases hqC with hqC|hqC
    all_goals simpa [prefixFrame,closing50,digits,exitCarry,hqC,Nat.add_assoc] using hd50
  have hp51 := eleven_twelve_prefix_four closing51
    3 5 7 d4 6 10 15 e4 D0 E0 rfl h51
  have hd51 := congrArg (List.drop 3) hp51
  have he : d4%10+(d4+exitCarry D0.reverse 0)%10=e4 := by
    simpa [prefixFrame,closing51,digits,exitCarry,hqD] using hd51
  have hp52 := eleven_twelve_prefix_four closing52
    6 10 15 e4 9 7 7 f4 E0 F0 rfl h52
  have hd52 := congrArg (List.drop 3) hp52
  have hf : (e4+1)%10+5+(e4+exitCarry E0.reverse 0)/10=f4 := by
    rcases hqE with hqE|hqE
    all_goals simpa [prefixFrame,closing52,digits,exitCarry,hqE,Nat.add_assoc] using hd52
  obtain ⟨rfl,hB0one⟩ := eleven_twelve_thirteen_fourth_scalar
    b4 c4 d4 e4 f4 (exitCarry B0.reverse 0) (exitCarry C0.reverse 1)
    (exitCarry D0.reverse 0) (exitCarry E0.reverse 0) (exitCarry F0.reverse 0)
    hdata.1 hc4 hd4 he4 hkB hkC hkD hkE hkF hqB hqD hqF hc hd he hf
  obtain ⟨rfl,rfl,hA0one⟩ := hdata.2 rfl
  have hlen : B0.length=A0.length := by
    have hn := accepted_length closing48 (a::b::3::9::A0)
      (5::6::6::13::B0) (by decide) h48
    simpa using hn
  have hw := ((eleven_twelve_closing48_exact (a::b::3::9::A0)
    (5::6::6::13::B0)).mp h48).2
  have hdrop := congrArg (List.drop 4) hw
  have htail : window A0 0 1 [exitCarry A0 0] [0] []=B0++[5] := by
    rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
    · simpa [window_cons,high_cons,hA0one,exitCarry] using hdrop
    · rcases hb with rfl|rfl
      all_goals simpa [window_cons,high_cons,hA0one,exitCarry] using hdrop
  exact eleven_twelve_shifted_zero_tail A0 B0 (exitCarry A0 0) 5
    hlen bA0 bB0 hA0one htail hB0one

#check "D64B_SOURCE40_BEFORE_032_first228_phase59_prefix911_no_phase50_prefix111213"

/-- The original phase59 prefix9,11 route excludes phase50 prefix11,12,13
on each independent lap and for every finite tail. -/
theorem first228_phase59_prefix911_no_phase50_prefix111213
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    Q ((76*k.val+202)%228)≠11::12::13::R := by
  intro h50
  obtain ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
      h48word,h49word,h50word,h51word,h52word,h53word,hR,hab,
      hBcarry,hDcarry,hFlow,hFcase,e48,e49,e50,e51,e52,
      hwmin,hcw,hcmin,hcases⟩ :=
    first228_phase59_prefix911_prefix1112_third_cases Q h k T (13::R) h59 h50
  have hc13 : c=13 := by
    simp only [List.cons.injEq] at hR
    exact hR.1.symm
  obtain rfl := hc13
  have h13 : g=7 ∧ u=15 ∧ z=7 ∧ exitCarry D.reverse 0=1 := by omega
  obtain ⟨rfl,rfl,rfl,hDhigh⟩ := h13
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have h6 : w=6 ∧ exitCarry B.reverse 0=1 := by omega
  obtain ⟨rfl,hBhigh⟩ := h6
  have hFhigh : exitCarry F.reverse 0=1 := by omega
  exact phases48_to52_no_prefix111213 a b v A B C D E F hab
    e48 e49 e50 e51 e52 bF hBhigh hDhigh hFhigh

#print axioms phases48_to52_no_prefix111213
#print axioms first228_phase59_prefix911_no_phase50_prefix111213
/-! Third coefficient12 is excluded using seven complete actual edges.
The phase53 alignment and both phase55 suffix carries are kept explicit. -/

#check "D64B_SOURCE40_BEFORE_033_eleven_twelve_prefix_five"

private theorem eleven_twelve_prefix_five
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d e x y z w t : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::e::A) (x::y::z::w::t::B)) :
    prefixFrame f [a,b,c,d,e] (exitCarry A.reverse f.highIn)=[x,y,z,w,t] := by
  have hp := take_window_prefix f [a,b,c,d,e] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d,e]++A)=
    f.targetLeft++(x::y::z::w::t::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

#check "D64B_SOURCE40_BEFORE_034_eleven_twelve_four_cell_predecessor_tail"

private theorem eleven_twelve_four_cell_predecessor_tail
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z w t : Nat) (A B : List Nat) (hg : Geometry f)
    (h : Accept f (a::b::c::d::A) (x::y::z::w::t::B)) :
    ∃ e E, A=e::E := by
  have hn := accepted_length f (a::b::c::d::A) (x::y::z::w::t::B) hg h
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons e E => exact ⟨e,E,rfl⟩

#check "D64B_SOURCE40_BEFORE_035_eleven_twelve_phase48_six_fourth_lower"

private theorem eleven_twelve_phase48_six_fourth_lower
    (a b v a4 b4 : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::a4::A) (5::6::6::b4::B)) :
    2≤b4 := by
  have hv := eleven_twelve_phase48_third_six_data a b v
    (a4::A) (b4::B) hab h48
  have ha4 : a4≤18 := h48.1 a4 (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a4+exitCarry A.reverse 1)/10=0 ∨
      (a4+exitCarry A.reverse 1)/10=1 := by omega
  have hp := eleven_twelve_prefix_four closing48
    a b v a4 5 6 6 b4 A B rfl h48
  have hd := congrArg (List.drop 3) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hv with rfl|rfl <;> rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hv with rfl|rfl <;> rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_036_eleven_twelve_phase48_six_fourth_five_data"

private theorem eleven_twelve_phase48_six_fourth_five_data
    (a b v a4 : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::a4::A) (5::6::6::5::B)) :
    a4=2 ∨ a4=11 := by
  have hv := eleven_twelve_phase48_third_six_data a b v
    (a4::A) (5::B) hab h48
  have ha4 : a4≤18 := h48.1 a4 (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a4+exitCarry A.reverse 1)/10=0 ∨
      (a4+exitCarry A.reverse 1)/10=1 := by omega
  have hl : (a4+1)/10=0 ∨ (a4+1)/10=1 := by omega
  have hr : a4/10=0 ∨ a4/10=1 := by omega
  have hd1 := Nat.mod_add_div (a4+1) 10
  have hd0 := Nat.mod_add_div a4 10
  have hp := eleven_twelve_prefix_four closing48
    a b v a4 5 6 6 5 A B rfl h48
  have hd := congrArg (List.drop 3) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hv with rfl|rfl <;> rcases hq with hq|hq <;>
      rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hd1
    all_goals rw [hr] at hd0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hv with rfl|rfl <;> rcases hq with hq|hq <;>
      rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at hd1
    all_goals rw [hr] at hd0
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_037_eleven_twelve_phase48_six_fifth_twelve"

private theorem eleven_twelve_phase48_six_fifth_twelve
    (a b v a4 a5 b5 : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::a4::a5::A) (5::6::6::5::b5::B)) :
    b5≤12 := by
  have hv := eleven_twelve_phase48_third_six_data a b v
    (a4::a5::A) (5::b5::B) hab h48
  have ha4 := eleven_twelve_phase48_six_fourth_five_data a b v a4
    (a5::A) (b5::B) hab h48
  have ha5 : a5≤18 := h48.1 a5 (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a5+exitCarry A.reverse 1)/10=0 ∨
      (a5+exitCarry A.reverse 1)/10=1 := by omega
  have hm0 : a5%10<10 := Nat.mod_lt _ (by decide)
  have hm1 : (a5+1)%10<10 := Nat.mod_lt _ (by decide)
  have hp := eleven_twelve_prefix_five closing48
    a b v a4 a5 5 6 6 5 b5 A B rfl h48
  have hd := congrArg (List.drop 4) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hv with rfl|rfl <;> rcases ha4 with rfl|rfl <;>
      rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hv with rfl|rfl <;> rcases ha4 with rfl|rfl <;>
      rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

#check "D64B_SOURCE40_BEFORE_038_phases48_to54_no_prefix111212"

/-- The coefficient12 branch contradicts its actual seven-edge route.
The complete phase53 alignment includes its terminal10, and the next
word has both reverse carry0 and forward carry1 exit0. Empty tails are
handled explicitly before the fourth and fifth column argument. -/
theorem phases48_to54_no_prefix111212
    (a b v : Nat) (A B C D E F J : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::6::B))
    (h49 : Accept closing49 (5::6::6::B) (11::12::12::C))
    (h50 : Accept closing50 (11::12::12::C) (3::5::6::D))
    (h51 : Accept closing51 (3::5::6::D) (6::10::12::E))
    (h52 : Accept closing52 (6::10::12::E) (9::7::4::F))
    (h53 : Accept closing53 (9::7::4::F)
      (14::8::(N152CarrySeparation.NeutralRunInverse.aligned F 0 0++[10])))
    (h54 : Accept closing54
      (14::8::(N152CarrySeparation.NeutralRunInverse.aligned F 0 0++[10]))
      (14::13::J))
    (bF : bounded F) (bJ : bounded J)
    (hB : exitCarry B.reverse 0=0)
    (hD : exitCarry D.reverse 0=0)
    (hF : exitCarry F.reverse 0=0)
    (hJhi : exitCarry J.reverse 0=0)
    (hJlo : exitCarry J 1=0) (hJne : J≠[]) : False := by
  obtain ⟨j,J0,rfl⟩ : ∃ j J0, J=j::J0 := by
    cases J with
    | nil => exact False.elim (hJne rfl)
    | cons j J0 => exact ⟨j,J0,rfl⟩
  cases F with
  | nil =>
    have he : Accept closing54 [14,8,10] (14::13::j::J0) := by
      simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits] using h54
    have hn := accepted_length closing54 [14,8,10] (14::13::j::J0)
      (by decide) he
    have hl : J0.length=0 := by
      simp only [List.length_cons,List.length_nil] at hn
      omega
    have hnil : J0=[] := List.length_eq_zero.mp hl
    subst J0
    have hp := eleven_twelve_prefix_three closing54 14 8 10 14 13 j [] [] rfl he
    have hd := congrArg (List.drop 2) hp
    have hj : j=9 := by
      simpa [prefixFrame,closing54,digits,exitCarry] using hd.symm
    obtain rfl := hj
    simp [exitCarry] at hJlo
  | cons f4 F0 =>
    have bF0 : bounded F0 := fun x hx => bF x (by simp [hx])
    have bJ0 : bounded J0 := fun x hx => bJ x (by simp [hx])
    have hkF : exitCarry F0.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bF0 x (List.mem_reverse.mp hx))
    have hkJ : exitCarry J0.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bJ0 x (List.mem_reverse.mp hx))
    have hqF : (f4+exitCarry F0.reverse 0)/10=0 := by
      simpa only [high_cons] using hF
    have hqJ : (j+exitCarry J0.reverse 0)/10=0 := by
      simpa only [high_cons] using hJhi
    have hfsmall : f4<10 := by omega
    have hfsum : f4+exitCarry F0.reverse 0<10 := by omega
    have hfmod : f4%10=f4 := Nat.mod_eq_of_lt hfsmall
    have hfplus : (f4+exitCarry F0.reverse 0)%10=
        f4+exitCarry F0.reverse 0 := Nat.mod_eq_of_lt hfsum
    have hfquot : f4/10=0 := by omega
    let t : Nat := 2*f4+exitCarry F0.reverse 0
    let K : List Nat := N152CarrySeparation.NeutralRunInverse.aligned F0 0 0++[10]
    have hK : N152CarrySeparation.NeutralRunInverse.aligned (f4::F0) 0 0++[10]=
        t::K := by
      simp [t,K,aligned_cons,hfmod,hfplus,hfquot,Nat.two_mul,Nat.add_assoc]
    have h54' : Accept closing54 (14::8::t::K) (14::13::j::J0) := by
      simpa only [hK] using h54
    have bt : t≤18 := h54'.1 t (by simp)
    have bK : bounded K := fun x hx => h54'.1 x (by simp [hx])
    have hkK : exitCarry K.reverse 1≤1 :=
      exit_bound _ 1 (by decide) (fun x hx => bK x (List.mem_reverse.mp hx))
    have hqt : t/10=0 ∨ t/10=1 := by omega
    have hqK : (t+exitCarry K.reverse 1)/10=0 ∨
        (t+exitCarry K.reverse 1)/10=1 := by omega
    have hp54 := eleven_twelve_prefix_three closing54 14 8 t 14 13 j K J0 rfl h54'
    have hd54 := congrArg (List.drop 2) hp54
    have hj : t%10+8+(t+exitCarry K.reverse 1)/10=j := by
      rcases hqK with hqK|hqK
      all_goals
        simpa [prefixFrame,closing54,digits,exitCarry,hqK,Nat.add_assoc] using hd54
    have htdef : t=2*f4+exitCarry F0.reverse 0 := rfl
    have hfchoice : f4=0 ∨ f4=5 := by
      have hdt := Nat.mod_add_div t 10
      rcases hqt with hqt|hqt <;> rcases hqK with hqK|hqK
      all_goals rw [hqt] at hdt
      all_goals rw [hqK] at hj
      all_goals omega
    obtain ⟨e4,E0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
      closing52 6 10 12 9 7 4 f4 E F0 (by decide) h52
    obtain ⟨d4,D0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
      closing51 3 5 6 6 10 12 e4 D E0 (by decide) h51
    obtain ⟨c4,C0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
      closing50 11 12 12 3 5 6 d4 C D0 (by decide) h50
    obtain ⟨b4,B0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
      closing49 5 6 6 11 12 12 c4 B C0 (by decide) h49
    obtain ⟨a4,A0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
      closing48 a b v 5 6 6 b4 A B0 (by decide) h48
    have bB0 : bounded B0 := fun x hx => h49.1 x (by simp [hx])
    have bC0 : bounded C0 := fun x hx => h50.1 x (by simp [hx])
    have bD0 : bounded D0 := fun x hx => h51.1 x (by simp [hx])
    have bE0 : bounded E0 := fun x hx => h52.1 x (by simp [hx])
    have hb4 : b4≤18 := h49.1 b4 (by simp)
    have hc4 : c4≤18 := h50.1 c4 (by simp)
    have hd4 : d4≤18 := h51.1 d4 (by simp)
    have he4 : e4≤18 := h52.1 e4 (by simp)
    have hkB : exitCarry B0.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bB0 x (List.mem_reverse.mp hx))
    have hkC : exitCarry C0.reverse 1≤1 :=
      exit_bound _ 1 (by decide) (fun x hx => bC0 x (List.mem_reverse.mp hx))
    have hkD : exitCarry D0.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bD0 x (List.mem_reverse.mp hx))
    have hkE : exitCarry E0.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bE0 x (List.mem_reverse.mp hx))
    have hqB : (b4+exitCarry B0.reverse 0)/10=0 := by
      simpa only [high_cons] using hB
    have hqD : (d4+exitCarry D0.reverse 0)/10=0 := by
      simpa only [high_cons] using hD
    have hqE : (e4+exitCarry E0.reverse 0)/10=0 ∨
        (e4+exitCarry E0.reverse 0)/10=1 := by omega
    have hp52 := eleven_twelve_prefix_four closing52
      6 10 12 e4 9 7 4 f4 E0 F0 rfl h52
    have hd52 := congrArg (List.drop 3) hp52
    have hf : (e4+1)%10+2+(e4+exitCarry E0.reverse 0)/10=f4 := by
      rcases hqE with hqE|hqE
      all_goals
        simpa [prefixFrame,closing52,digits,exitCarry,hqE,Nat.add_assoc] using hd52
    have hf5 : f4=5 := by omega
    obtain rfl := hf5
    have hechoice : e4=2 ∨ e4=11 := by
      have hde := Nat.mod_add_div (e4+1) 10
      have hel : (e4+1)/10=0 ∨ (e4+1)/10=1 := by omega
      rcases hel with hel|hel <;> rcases hqE with hqE|hqE
      all_goals rw [hel] at hde
      all_goals rw [hqE] at hf
      all_goals omega
    have hqC : (c4+exitCarry C0.reverse 1)/10=0 ∨
        (c4+exitCarry C0.reverse 1)/10=1 := by omega
    have hp50 := eleven_twelve_prefix_four closing50
      11 12 12 c4 3 5 6 d4 C0 D0 rfl h50
    have hd50 := congrArg (List.drop 3) hp50
    have hd : (c4+1)%10+2+(c4+exitCarry C0.reverse 1)/10=d4 := by
      rcases hqC with hqC|hqC
      all_goals
        simpa [prefixFrame,closing50,digits,exitCarry,hqC,Nat.add_assoc] using hd50
    have hdsmall : d4<10 := by omega
    have hdsum : d4+exitCarry D0.reverse 0<10 := by omega
    have hdm : d4%10=d4 := Nat.mod_eq_of_lt hdsmall
    have hdsm : (d4+exitCarry D0.reverse 0)%10=
        d4+exitCarry D0.reverse 0 := Nat.mod_eq_of_lt hdsum
    have hp51 := eleven_twelve_prefix_four closing51
      3 5 6 d4 6 10 12 e4 D0 E0 rfl h51
    have hd51 := congrArg (List.drop 3) hp51
    have he : d4%10+(d4+exitCarry D0.reverse 0)%10=e4 := by
      simpa [prefixFrame,closing51,digits,exitCarry,hqD] using hd51
    rw [hdm,hdsm] at he
    have hDE : d4=5 ∧ e4=11 ∧ exitCarry D0.reverse 0=1 := by omega
    obtain ⟨rfl,rfl,hDnext⟩ := hDE
    have hcchoice : c4=2 ∨ c4=11 := by
      have hdc := Nat.mod_add_div (c4+1) 10
      have hcl : (c4+1)/10=0 ∨ (c4+1)/10=1 := by omega
      rcases hcl with hcl|hcl <;> rcases hqC with hqC|hqC
      all_goals rw [hcl] at hdc
      all_goals rw [hqC] at hd
      all_goals omega
    have hbmin := eleven_twelve_phase48_six_fourth_lower a b v a4 b4 A0 B0 hab h48
    have hbsmall : b4<10 := by omega
    have hbsum : b4+exitCarry B0.reverse 0<10 := by omega
    have hbm : b4%10=b4 := Nat.mod_eq_of_lt hbsmall
    have hbsm : (b4+exitCarry B0.reverse 0)%10=
        b4+exitCarry B0.reverse 0 := Nat.mod_eq_of_lt hbsum
    have hp49 := eleven_twelve_prefix_four closing49
      5 6 6 b4 11 12 12 c4 B0 C0 rfl h49
    have hd49 := congrArg (List.drop 3) hp49
    have hc : b4%10+(b4+exitCarry B0.reverse 0)%10=c4 := by
      simpa [prefixFrame,closing49,f5,digits,exitCarry,hqB] using hd49
    rw [hbm,hbsm] at hc
    have hBC : b4=5 ∧ c4=11 ∧ exitCarry B0.reverse 0=1 := by omega
    obtain ⟨rfl,rfl,hBnext⟩ := hBC
    obtain ⟨d5,D1,rfl⟩ : ∃ d5 D1, D0=d5::D1 := by
      cases D0 with
      | nil => simp [exitCarry] at hDnext
      | cons d5 D1 => exact ⟨d5,D1,rfl⟩
    obtain ⟨c5,C1,rfl⟩ := eleven_twelve_four_cell_predecessor_tail
      closing50 11 12 12 11 3 5 6 5 d5 C0 D1 (by decide) h50
    obtain ⟨b5,B1,rfl⟩ := eleven_twelve_four_cell_predecessor_tail
      closing49 5 6 6 5 11 12 12 11 c5 B0 C1 (by decide) h49
    obtain ⟨a5,A1,rfl⟩ := eleven_twelve_four_cell_predecessor_tail
      closing48 a b v a4 5 6 6 5 b5 A0 B1 (by decide) h48
    have hb5 := eleven_twelve_phase48_six_fifth_twelve
      a b v a4 a5 b5 A1 B1 hab h48
    have bB1 : bounded B1 := fun x hx => h49.1 x (by simp [hx])
    have bC1 : bounded C1 := fun x hx => h50.1 x (by simp [hx])
    have bD1 : bounded D1 := fun x hx => h51.1 x (by simp [hx])
    have hkB1 : exitCarry B1.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bB1 x (List.mem_reverse.mp hx))
    have hkC1 : exitCarry C1.reverse 1≤1 :=
      exit_bound _ 1 (by decide) (fun x hx => bC1 x (List.mem_reverse.mp hx))
    have hkD1 : exitCarry D1.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bD1 x (List.mem_reverse.mp hx))
    have hqB1 : (b5+exitCarry B1.reverse 0)/10=1 := by
      simpa only [high_cons] using hBnext
    have hp495 := eleven_twelve_prefix_five closing49
      5 6 6 5 b5 11 12 12 11 c5 B1 C1 rfl h49
    have hd495 := congrArg (List.drop 4) hp495
    have hc5 : b5%10+(b5+exitCarry B1.reverse 0)%10=c5 := by
      simpa [prefixFrame,closing49,f5,digits,exitCarry,hqB1] using hd495
    have hbq : b5/10=0 ∨ b5/10=1 := by omega
    have hdb := Nat.mod_add_div b5 10
    have hdbk := Nat.mod_add_div (b5+exitCarry B1.reverse 0) 10
    rw [hqB1] at hdbk
    have hsmallC : c5=9 ∨ c5≤5 := by
      rcases hbq with hbq|hbq
      all_goals rw [hbq] at hdb
      all_goals omega
    have hc9 : c5≤9 := by omega
    have hqC1 : (c5+exitCarry C1.reverse 1)/10=0 ∨
        (c5+exitCarry C1.reverse 1)/10=1 := by omega
    have hp505 := eleven_twelve_prefix_five closing50
      11 12 12 11 c5 3 5 6 5 d5 C1 D1 rfl h50
    have hd505 := congrArg (List.drop 4) hp505
    have hd5 : (c5+1)%10+1+(c5+exitCarry C1.reverse 1)/10=d5 := by
      rcases hqC1 with hqC1|hqC1
      all_goals
        simpa [prefixFrame,closing50,digits,exitCarry,hqC1,Nat.add_assoc] using hd505
    have hd7 : d5≤7 := by
      rcases hsmallC with hc|hc
      · simp only [hc,Nat.reduceAdd,Nat.reduceMod] at hd5
        omega
      · have hm : (c5+1)%10=c5+1 := Nat.mod_eq_of_lt (by omega)
        rw [hm] at hd5
        omega
    have hqD1 : (d5+exitCarry D1.reverse 0)/10=1 := by
      simpa only [high_cons] using hDnext
    omega

#check "D64B_SOURCE40_BEFORE_039_first228_phase59_prefix911_no_phase50_prefix111212"

/-- The phase59 prefix9,11 route excludes phase50 prefix11,12,12 on
every original Fin3 lap. All seven edges use the same Q and physical tails. -/
theorem first228_phase59_prefix911_no_phase50_prefix111212
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    Q ((76*k.val+202)%228)≠11::12::12::R := by
  intro h50
  obtain ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
      h48word,h49word,h50word,h51word,h52word,h53word,hR,hab,
      hBcarry,hDcarry,hFlow,hFcase,e48,e49,e50,e51,e52,
      hwmin,hcw,hcmin,hcases⟩ :=
    first228_phase59_prefix911_prefix1112_third_cases Q h k T (12::R) h59 h50
  have hc12 : c=12 := by
    simp only [List.cons.injEq] at hR
    exact hR.1.symm
  obtain rfl := hc12
  have h12 : g=6 ∧ u=12 ∧ z=4 ∧ exitCarry D.reverse 0=0 := by omega
  obtain ⟨rfl,rfl,rfl,hDzero⟩ := h12
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have h6 : w=6 ∧ exitCarry B.reverse 0=0 := by omega
  obtain ⟨rfl,hBzero⟩ := h6
  have hFzero : exitCarry F.reverse 0=0 := by omega
  obtain ⟨u55,v54,z53,J,H,bJ,bH,h55,h54,h53,h53cases,
      hHlo,hJhi,hJlo,hJne,hJlen,hJtail⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  have hmatch : z53=4 ∧ H=F := by
    have hh := h53.symm.trans h53word
    simp only [List.cons.injEq] at hh
    exact ⟨hh.2.2.1,hh.2.2.2⟩
  rw [hmatch.1] at h53cases
  have hUV : u55=13 ∧ v54=8 := by omega
  rw [hUV.2,hmatch.2] at h54
  rw [hUV.1] at h55
  let s : Nat := (76*k.val+205)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=53 := by dsimp [s]; omega
  have hm1 : (s+1)%76=54 := by dsimp [s]; omega
  have hr1 : (76*k.val+206)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+207)%228=s+2 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he53 : Accept closing53 (Q s) (Q (s+1)) := by
    simpa only [hm0,table53,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he54 : Accept closing54 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table54,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht53 : Q s=9::7::4::F := by simpa only [s] using h53word
  have ht54 : Q (s+1)=14::8::(aligned F 0 0++[10]) := by
    simpa only [hr1] using h54
  have ht55 : Q (s+2)=14::13::J := by simpa only [hr2] using h55
  have e53 : Accept closing53 (9::7::4::F) (14::8::(aligned F 0 0++[10])) := by
    simpa only [ht53,ht54] using he53
  have e54 : Accept closing54 (14::8::(aligned F 0 0++[10])) (14::13::J) := by
    simpa only [ht54,ht55] using he54
  exact phases48_to54_no_prefix111212 a b v A B C D E F J hab
    e48 e49 e50 e51 e52 e53 e54 bF bJ hBzero hDzero hFzero hJhi hJlo hJne

#print axioms phases48_to54_no_prefix111212
#print axioms first228_phase59_prefix911_no_phase50_prefix111212

#check "D64B_SOURCE40_BEFORE_040_phases48_to52_prefix111214_local_witness"

/-- A concrete compatible five-edge chain with phase50 third14.
It prevents treating only phases48--52 and the displayed tail carries
as a universal obstruction. It is not an original First228 witness. -/
theorem phases48_to52_prefix111214_local_witness :
    Accept closing48 [3,12,4,1,1,4] [5,6,7,5,2,5] ∧
    Accept closing49 [5,6,7,5,2,5] [11,12,14,10,4,10] ∧
    Accept closing50 [11,12,14,10,4,10] [3,5,8,6,5,5] ∧
    Accept closing51 [3,5,8,6,5,5] [6,10,16,12,10,10] ∧
    Accept closing52 [6,10,16,12,10,10] [9,7,8,10,4,2] ∧
    bounded [10,4,2] ∧
    exitCarry ([5,2,5] : List Nat).reverse 0=0 ∧
    exitCarry ([6,5,5] : List Nat).reverse 0=0 ∧
    exitCarry ([10,4,2] : List Nat).reverse 0=1 ∧
    exitCarry ([10,4,2] : List Nat) 0=0 := by
  simp [Accept,bounded,frameWindow,closing48,closing49,closing50,
    closing51,closing52,f5,window,digits,exitCarry,List.zipWith]

#print axioms phases48_to52_prefix111214_local_witness

#check "D64B_SOURCE40_ALL_40_DECLARATIONS_COMPLETE"

end N228ClosingPrefix85
