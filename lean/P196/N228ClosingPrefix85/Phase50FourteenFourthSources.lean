import P196.N228ClosingPrefix85.Phase44EarlierSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! Fixed phase50 third-cell 14: fourth-cell restrictions on the original Q.
The generic prefix, length, third-coordinate and phase54 helpers below are
name-only copies from retained source80 (d9a6bdce56585daa1f590bae16e155e22ef276f9).
The two arithmetic lemmas reuse the checked scalar diagnostic
15ea6189495e64130969005bb462067952f08d44. New fixed-14 adapters avoid the pending
general third-coordinate enumeration. Compilation status is recorded separately. -/

private theorem fourteen_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::B)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem fourteen_prefix_four
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z w : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::A) (x::y::z::w::B)) :
    prefixFrame f [a,b,c,d] (exitCarry A.reverse f.highIn)=[x,y,z,w] := by
  have hp := take_window_prefix f [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d]++A)=f.targetLeft++(x::y::z::w::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem fourteen_predecessor_tail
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

private theorem fourteen_phase49_third
    (w c : Nat) (B C : List Nat)
    (h49 : Accept closing49 (5::6::w::B) (11::12::c::C))
    (hB : exitCarry (w::B).reverse 0=0) :
    c=2*w+exitCarry B.reverse 0 := by
  have hq : (w+exitCarry B.reverse 0)/10=0 := by
    simpa only [high_cons] using hB
  have hp := fourteen_prefix_three closing49 5 6 w 11 12 c B C rfl h49
  have hd := congrArg (List.drop 2) hp
  have he : w%10+(w+exitCarry B.reverse 0)%10=c := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,hq] using hd
  have hsmall : w+exitCarry B.reverse 0<10 := by omega
  have hw : w<10 := by omega
  rw [Nat.mod_eq_of_lt hw,Nat.mod_eq_of_lt hsmall] at he
  omega

private theorem fourteen_phase50_third
    (c g : Nat) (C D : List Nat)
    (h50 : Accept closing50 (11::12::c::C) (3::5::g::D)) :
    (c+1)%10+2+(c+exitCarry C.reverse 1)/10=g := by
  have hc : c≤18 := h50.1 c (by simp)
  have bC : bounded C := fun x hx => h50.1 x (by simp [hx])
  have hk : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry C.reverse 1)/10=0 ∨
      (c+exitCarry C.reverse 1)/10=1 := by omega
  have hp := fourteen_prefix_three closing50 11 12 c 3 5 g C D rfl h50
  have hd := congrArg (List.drop 2) hp
  rcases hq with hq|hq
  all_goals simpa [prefixFrame,closing50,digits,exitCarry,hq,Nat.add_assoc] using hd

private theorem fourteen_phase51_third
    (g u : Nat) (D E : List Nat)
    (h51 : Accept closing51 (3::5::g::D) (6::10::u::E))
    (hD : exitCarry (g::D).reverse 0=0) :
    g%10+(g+exitCarry D.reverse 0)%10=u := by
  have hq : (g+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hD
  have hp := fourteen_prefix_three closing51 3 5 g 6 10 u D E rfl h51
  have hd := congrArg (List.drop 2) hp
  simpa [prefixFrame,closing51,digits,exitCarry,hq] using hd

private theorem fourteen_phase52_third
    (u z : Nat) (E F : List Nat)
    (h52 : Accept closing52 (6::10::u::E) (9::7::z::F)) :
    (u+1)%10+(u+exitCarry E.reverse 0)/10=z := by
  have hu : u≤18 := h52.1 u (by simp)
  have bE : bounded E := fun x hx => h52.1 x (by simp [hx])
  have hk : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have hq : (u+exitCarry E.reverse 0)/10=0 ∨
      (u+exitCarry E.reverse 0)/10=1 := by omega
  have hp := fourteen_prefix_three closing52 6 10 u 9 7 z E F rfl h52
  have hd := congrArg (List.drop 2) hp
  rcases hq with hq|hq
  all_goals simpa [prefixFrame,closing52,digits,exitCarry,hq] using hd

private theorem fourteen_phase48_third_seven_data
    (a b v : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::A) (5::6::7::B)) :
    v=4 ∨ v=13 := by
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
  have hp := fourteen_prefix_three closing48 a b v 5 6 7 A B rfl h48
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

private theorem fourteen_shared_phase54_tail_first
    (f j : Nat) (F0 J0 : List Nat)
    (hf : f≤16) (bF0 : bounded F0)
    (hF : exitCarry (f::F0).reverse 0=1)
    (hJ : exitCarry (j::J0).reverse 0=0)
    (h54 : Accept closing54
      (14::17::(aligned (f::F0) 0 0++[10]))
      (14::13::j::J0)) :
    f=9 ∨ f=10 ∨ f=14 ∨ f=15 := by
  have hkF : exitCarry F0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF0 x (List.mem_reverse.mp hx))
  have hqF : (f+exitCarry F0.reverse 0)/10=1 := by
    simpa only [high_cons] using hF
  have hqJ : (j+exitCarry J0.reverse 0)/10=0 := by
    simpa only [high_cons] using hJ
  let t : Nat := f%10+(f+exitCarry F0.reverse 0)%10
  let K : List Nat := aligned F0 (f/10) 0++[10]
  have hK : aligned (f::F0) 0 0++[10]=t::K := by
    simp [t,K,aligned_cons]
  have h54' : Accept closing54 (14::17::t::K) (14::13::j::J0) := by
    simpa only [hK] using h54
  have bt : t≤18 := h54'.1 t (by simp)
  have bK : bounded K := fun x hx => h54'.1 x (by simp [hx])
  have hkK : exitCarry K.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bK x (List.mem_reverse.mp hx))
  have hqK : (t+exitCarry K.reverse 1)/10=0 ∨
      (t+exitCarry K.reverse 1)/10=1 := by omega
  have hp := fourteen_prefix_three closing54
    14 17 t 14 13 j K J0 rfl h54'
  have hd := congrArg (List.drop 2) hp
  have hj : (t+1)%10+7+(t+exitCarry K.reverse 1)/10=j := by
    rcases hqK with hqK|hqK
    all_goals
      simpa [prefixFrame,closing54,digits,exitCarry,hqK,Nat.add_assoc] using hd
  have ht : t=f%10+(f+exitCarry F0.reverse 0)%10 := rfl
  have df := Nat.mod_add_div f 10
  have dg := Nat.mod_add_div (f+exitCarry F0.reverse 0) 10
  have dt := Nat.mod_add_div (t+1) 10
  rw [hqF] at dg
  have hfl : f/10=0 ∨ f/10=1 := by omega
  have htl : (t+1)/10=0 ∨ (t+1)/10=1 := by omega
  rcases hfl with hfl|hfl <;> rcases htl with htl|htl <;>
    rcases hqK with hqK|hqK
  all_goals rw [hfl] at df
  all_goals rw [htl] at dt
  all_goals rw [hqK] at hj
  all_goals omega

private theorem fourteen_fourth_d_cases
    (d e f kD kE : Nat)
    (hdMin : 4≤d) (hdSmall : d+kD<10) (he : e≤18)
    (hkD : kD≤1) (hkE : kE≤1)
    (heq : e=2*d+kD)
    (hfEq : f=(e+1)%10+6+(e+kE)/10)
    (hf : f=9 ∨ f=10 ∨ f=14 ∨ f=15) :
    d=4 ∨ d=5 ∨ d=6 ∨ d=8 := by
  have hl : (e+1)/10=0 ∨ (e+1)/10=1 := by omega
  have hr : (e+kE)/10=0 ∨ (e+kE)/10=1 := by omega
  have de := Nat.mod_add_div (e+1) 10
  rcases hl with hl|hl <;> rcases hr with hr|hr
  all_goals simp only [hl,hr] at de hfEq
  all_goals omega

private theorem fourteen_fourth_scalar
    (b c d e f kB kC kD kE : Nat)
    (hb : 3≤b) (hB : b+kB<10) (he : e≤18)
    (hkB : kB≤1) (hkC : kC≤1) (hkD : kD≤1) (hkE : kE≤1)
    (h49 : c=2*b+kB)
    (h50 : d=(c+1)%10+4+(c+kC)/10)
    (hD : d+kD<10)
    (h51 : e=d%10+(d+kD)%10)
    (h52 : f=(e+1)%10+6+(e+kE)/10)
    (hf : f=9 ∨ f=10 ∨ f=14 ∨ f=15) :
    (b=4 ∧ kB=1) ∨ (b=5 ∧ kB=0) ∨ (b=6 ∧ kB=0) := by
  have hc : c≤18 := by omega
  have hdMin : 4≤d := by omega
  have hdSmall : d<10 := by omega
  have heq : e=2*d+kD := by
    rw [Nat.mod_eq_of_lt hdSmall,Nat.mod_eq_of_lt hD] at h51
    omega
  have hdCases := fourteen_fourth_d_cases d e f kD kE
    hdMin hD he hkD hkE heq h52 hf
  have hl : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  have hr : (c+kC)/10=0 ∨ (c+kC)/10=1 := by omega
  have dc := Nat.mod_add_div (c+1) 10
  rcases hl with hl|hl <;> rcases hr with hr|hr
  all_goals simp only [hl,hr] at dc h50
  all_goals omega

private theorem fourteen_fixed_thirds
    (w g u z : Nat) (B C D E F : List Nat)
    (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8)
    (h49 : Accept closing49 (5::6::w::B) (11::12::14::C))
    (h50 : Accept closing50 (11::12::14::C) (3::5::g::D))
    (h51 : Accept closing51 (3::5::g::D) (6::10::u::E))
    (h52 : Accept closing52 (6::10::u::E) (9::7::z::F))
    (hB : exitCarry (w::B).reverse 0=0)
    (hD : exitCarry (g::D).reverse 0=0) :
    w=7 ∧ g=8 ∧ u=16 ∧ z=8 ∧
      exitCarry B.reverse 0=0 ∧ exitCarry D.reverse 0=0 := by
  have bB : bounded B := fun x hx => h49.1 x (by simp [hx])
  have bC : bounded C := fun x hx => h50.1 x (by simp [hx])
  have bD : bounded D := fun x hx => h51.1 x (by simp [hx])
  have bE : bounded E := fun x hx => h52.1 x (by simp [hx])
  have kB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have kC : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have kD : exitCarry D.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
  have kE : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have ew := fourteen_phase49_third w 14 B C h49 hB
  have hw : w=7 ∧ exitCarry B.reverse 0=0 := by omega
  have eg := fourteen_phase50_third 14 g C D h50
  have qC : (14+exitCarry C.reverse 1)/10=1 := by omega
  rw [qC] at eg
  have hg : g=8 := by omega
  rcases hg with rfl
  have eu := fourteen_phase51_third 8 u D E h51 hD
  have smallD : 8+exitCarry D.reverse 0<10 := by omega
  rw [Nat.mod_eq_of_lt smallD] at eu
  have hu : u=16+exitCarry D.reverse 0 := by omega
  have ez := fourteen_phase52_third u z E F h52
  have qE : (u+exitCarry E.reverse 0)/10=1 := by omega
  have qU : (u+1)/10=1 := by omega
  have decU := Nat.mod_add_div (u+1) 10
  rw [qU] at decU
  rw [qE] at ez
  exact ⟨hw.1,rfl,by omega,by omega,hw.2,by omega⟩

private theorem fourteen_predecessor_fourth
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

private theorem fourteen_phase48_seven_fourth_lower
    (a b v a4 b4 : Nat) (A B : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::a4::A) (5::6::7::b4::B)) :
    3≤b4 := by
  have hv := fourteen_phase48_third_seven_data a b v
    (a4::A) (b4::B) hab h48
  have ha4 : a4≤18 := h48.1 a4 (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a4+exitCarry A.reverse 1)/10=0 ∨
      (a4+exitCarry A.reverse 1)/10=1 := by omega
  have hp := fourteen_prefix_four closing48
    a b v a4 5 6 7 b4 A B rfl h48
  have hd := congrArg (List.drop 3) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hv with rfl|rfl <;> rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega
  · rcases hb with rfl|rfl
    all_goals rcases hv with rfl|rfl <;> rcases hq with hq|hq
    all_goals simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
    all_goals omega

private theorem fourteen_fourth_full_chain
    (b c d e f j : Nat) (B C D E F J : List Nat)
    (hbMin : 3≤b) (bF : bounded F)
    (hB : exitCarry (b::B).reverse 0=0)
    (hD : exitCarry (d::D).reverse 0=0)
    (hF : exitCarry (f::F).reverse 0=1)
    (hJ : exitCarry (j::J).reverse 0=0)
    (e49 : Accept closing49 (5::6::7::b::B) (11::12::14::c::C))
    (e50 : Accept closing50 (11::12::14::c::C) (3::5::8::d::D))
    (e51 : Accept closing51 (3::5::8::d::D) (6::10::16::e::E))
    (e52 : Accept closing52 (6::10::16::e::E) (9::7::8::f::F))
    (e54 : Accept closing54
      (14::17::(aligned (f::F) 0 0++[10])) (14::13::j::J)) :
    (b=4 ∧ exitCarry B.reverse 0=1 ∧ c=9) ∨
    (b=5 ∧ exitCarry B.reverse 0=0 ∧ c=10) ∨
    (b=6 ∧ exitCarry B.reverse 0=0 ∧ c=12) := by
  have bb : b≤18 := e49.1 b (by simp)
  have bc : c≤18 := e50.1 c (by simp)
  have bd : d≤18 := e51.1 d (by simp)
  have be : e≤18 := e52.1 e (by simp)
  have bB : bounded B := fun x hx => e49.1 x (by simp [hx])
  have bC : bounded C := fun x hx => e50.1 x (by simp [hx])
  have bD : bounded D := fun x hx => e51.1 x (by simp [hx])
  have bE : bounded E := fun x hx => e52.1 x (by simp [hx])
  have kB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have kC : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have kD : exitCarry D.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
  have kE : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have qB : (b+exitCarry B.reverse 0)/10=0 := by
    simpa only [high_cons] using hB
  have smallB : b+exitCarry B.reverse 0<10 :=
    Nat.lt_of_div_eq_zero (by decide) qB
  have qD : (d+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hD
  have smallD : d+exitCarry D.reverse 0<10 :=
    Nat.lt_of_div_eq_zero (by decide) qD
  have qC : (c+exitCarry C.reverse 1)/10=0 ∨
      (c+exitCarry C.reverse 1)/10=1 := by
    clear hbMin bF hB hD hF hJ e49 e50 e51 e52 e54 bb bd be
      bB bC bD bE kB kD kE qB smallB qD smallD
    omega
  have qE : (e+exitCarry E.reverse 0)/10=0 ∨
      (e+exitCarry E.reverse 0)/10=1 := by
    clear hbMin bF hB hD hF hJ e49 e50 e51 e52 e54 bb bc bd
      bB bC bD bE kB kC kD qB smallB qD smallD qC
    omega
  have hp49 := fourteen_prefix_four closing49
    5 6 7 b 11 12 14 c B C rfl e49
  have hd49 := congrArg (List.drop 3) hp49
  have he49raw : b%10+(b+exitCarry B.reverse 0)%10=c := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,qB] using hd49
  have smallb : b<10 :=
    Nat.lt_of_le_of_lt (Nat.le_add_right b (exitCarry B.reverse 0)) smallB
  rw [Nat.mod_eq_of_lt smallb,Nat.mod_eq_of_lt smallB] at he49raw
  have he49 : c=2*b+exitCarry B.reverse 0 := by
    simpa only [Nat.two_mul,Nat.add_assoc] using he49raw.symm
  have hp50 := fourteen_prefix_four closing50
    11 12 14 c 3 5 8 d C D rfl e50
  have hd50 := congrArg (List.drop 3) hp50
  have he50 : (c+1)%10+4+(c+exitCarry C.reverse 1)/10=d := by
    rcases qC with qC|qC
    all_goals
      simpa [prefixFrame,closing50,digits,exitCarry,qC,Nat.add_assoc] using hd50
  have hp51 := fourteen_prefix_four closing51
    3 5 8 d 6 10 16 e D E rfl e51
  have hd51 := congrArg (List.drop 3) hp51
  have he51 : d%10+(d+exitCarry D.reverse 0)%10=e := by
    simpa [prefixFrame,closing51,digits,exitCarry,qD] using hd51
  have hp52 := fourteen_prefix_four closing52
    6 10 16 e 9 7 8 f E F rfl e52
  have hd52 := congrArg (List.drop 3) hp52
  have he52 : (e+1)%10+6+(e+exitCarry E.reverse 0)/10=f := by
    rcases qE with qE|qE
    all_goals
      simpa [prefixFrame,closing52,digits,exitCarry,qE,Nat.add_assoc] using hd52
  have hf : f≤16 := by
    clear hbMin bF hB hD hF hJ e49 e50 e51 e52 e54 bb bc bd
      bB bC bD bE kB kC kD qB smallB qD smallD qC qE
      hp49 hd49 he49raw smallb he49 hp50 hd50 he50
      hp51 hd51 he51 hp52 hd52
    have hm : (e+1)%10<10 := Nat.mod_lt _ (by decide)
    have hq : (e+exitCarry E.reverse 0)/10≤1 := by omega
    omega
  have hfcases := fourteen_shared_phase54_tail_first f j F J
    hf bF hF hJ e54
  have result := fourteen_fourth_scalar b c d e f
    (exitCarry B.reverse 0) (exitCarry C.reverse 1)
    (exitCarry D.reverse 0) (exitCarry E.reverse 0)
    hbMin smallB be kB kC kD kE he49 he50.symm smallD he51.symm he52.symm hfcases
  rcases result with ⟨hb,hk⟩|⟨hb,hk⟩|⟨hb,hk⟩
  · exact Or.inl ⟨hb,hk,by simpa only [hb,hk] using he49⟩
  · exact Or.inr (Or.inl ⟨hb,hk,by simpa only [hb,hk] using he49⟩)
  · exact Or.inr (Or.inr ⟨hb,hk,by simpa only [hb,hk] using he49⟩)

/-- The actual phase59 route with phase50 third coefficient14 forces a
nonempty fourth cell. Its phase49 value, reverse carry and phase50 image
are correlated as (4,1,9), (5,0,10) or (6,0,12), on each original Fin3 lap. -/
theorem first228_phase59_prefix911_prefix111214_fourth_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R) :
    ∃ b4 c4 B C, bounded B ∧ bounded C ∧
      Q ((76*k.val+201)%228)=5::6::7::b4::B ∧
      Q ((76*k.val+202)%228)=11::12::14::c4::C ∧ R=c4::C ∧
      ((b4=4 ∧ exitCarry B.reverse 0=1 ∧ c4=9) ∨
       (b4=5 ∧ exitCarry B.reverse 0=0 ∧ c4=10) ∨
       (b4=6 ∧ exitCarry B.reverse 0=0 ∧ c4=12)) := by
  obtain ⟨u55,v54,z,J,F,bJ,bF,h55,h54,h53,h53cases,h53rest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  have hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8 := by omega
  obtain ⟨E0,D0,H0,a0,b0,bE0,bD0,bH0,hword,hfuture⟩ :=
    first228_phase53_prefix97_phase50_sources Q h k (z::F) h53
  have hab0 : a0=11 ∧ b0=12 := by
    have hw := hword.symm.trans h50word
    simp only [List.cons.injEq] at hw
    exact ⟨hw.1,hw.2.1⟩
  rcases hfuture with ⟨h52word,h51word,hDcarry,ha0,hb0⟩|
      ⟨h52word,h51word,hcarry,ha0,hb0⟩|⟨h52word,h51word,hcarry,hpair⟩
  · obtain ⟨a,b,c49,d49,A0,B0,bA0,bB0,h48word,h49word,e48,e49,hpast⟩ :=
      first228_phase50_remaining_earlier_sources Q h k (14::R) 11 12 h50word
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
      have ht50 : Q s=11::12::14::R := by simpa only [s] using h50word
      have ht51 : Q (s+1)=3::5::D0 := by simpa only [hr1] using h51word
      have ht52 : Q (s+2)=6::10::E0 := by simpa only [hr2] using h52word
      have ht53 : Q (s+3)=9::7::z::F := by simpa only [hr3] using h53
      have e50 : Accept closing50 (11::12::14::R) (3::5::D0) := by
        simpa only [ht50,ht51] using he50
      have e51 : Accept closing51 (3::5::D0) (6::10::E0) := by
        simpa only [ht51,ht52] using he51
      have e52 : Accept closing52 (6::10::E0) (9::7::z::F) := by
        simpa only [ht52,ht53] using he52
      obtain ⟨u,E,rfl⟩ := fourteen_predecessor_tail
        closing52 6 10 9 7 z E0 F (by decide) e52
      obtain ⟨g,D,rfl⟩ := fourteen_predecessor_tail
        closing51 3 5 6 10 u D0 E (by decide) e51
      obtain ⟨w,B,rfl⟩ := fourteen_predecessor_tail
        closing49 5 6 11 12 14 B0 R (by decide) e49
      obtain ⟨v,A,rfl⟩ := fourteen_predecessor_tail
        closing48 a b 5 6 w A0 B (by decide) e48
      obtain ⟨rfl,rfl,rfl,rfl,hBhigh,hDhigh⟩ :=
        fourteen_fixed_thirds w g u z B R D E F hz e49 e50 e51 e52 hBcarry hDcarry
      have hFhigh : exitCarry F.reverse 0=1 := by omega
      have hUV : u55=13 ∧ v54=17 := by omega
      rcases hUV with ⟨rfl,rfl⟩
      have hFne : F≠[] := by
        intro hf
        simp [hf,exitCarry] at hFhigh
      cases F with
      | nil => exact (hFne rfl).elim
      | cons f4 F0 =>
        obtain ⟨e4,E1,rfl⟩ := fourteen_predecessor_fourth
          closing52 6 10 16 9 7 8 f4 E F0 (by decide) e52
        obtain ⟨d4,D1,rfl⟩ := fourteen_predecessor_fourth
          closing51 3 5 8 6 10 16 e4 D E1 (by decide) e51
        obtain ⟨c4,C1,rfl⟩ := fourteen_predecessor_fourth
          closing50 11 12 14 3 5 8 d4 R D1 (by decide) e50
        obtain ⟨b4,B1,rfl⟩ := fourteen_predecessor_fourth
          closing49 5 6 7 11 12 14 c4 B C1 (by decide) e49
        obtain ⟨a4,A1,rfl⟩ := fourteen_predecessor_fourth
          closing48 a b v 5 6 7 b4 A B1 (by decide) e48
        have hbMin := fourteen_phase48_seven_fourth_lower
          a b v a4 b4 A1 B1 hab e48
        have hJne : J≠[] := h53rest.2.2.2.1
        cases J with
        | nil => exact (hJne rfl).elim
        | cons j J0 =>
          let t : Nat := (76*k.val+206)%228
          have ht : t<228 := Nat.mod_lt _ (by decide)
          have ht1 : t+1<228 := by dsimp [t]; omega
          have htm : t%76=54 := by dsimp [t]; omega
          have htr : (76*k.val+207)%228=t+1 := by dsimp [t]; omega
          have hedge : Accept closing54 (Q t) (Q (t+1)) := by
            simpa only [htm,table54,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt ht1]
              using hl t ht
          have htSource : Q t=14::17::(aligned (f4::F0) 0 0++[10]) := by
            simpa only [t] using h54
          have htTarget : Q (t+1)=14::13::j::J0 := by
            simpa only [htr] using h55
          have e54 : Accept closing54
              (14::17::(aligned (f4::F0) 0 0++[10])) (14::13::j::J0) := by
            simpa only [htSource,htTarget] using hedge
          have bF0 : bounded F0 := fun x hx => bF x (by simp [hx])
          have result := fourteen_fourth_full_chain b4 c4 d4 e4 f4 j
            B1 C1 D1 E1 F0 J0 hbMin bF0 hBhigh hDhigh hFhigh
            h53rest.2.1 e49 e50 e51 e52 e54
          have bB1 : bounded B1 := fun x hx => e49.1 x (by simp [hx])
          have bC1 : bounded C1 := fun x hx => e50.1 x (by simp [hx])
          exact ⟨b4,c4,B1,C1,bB1,bC1,h49word,h50word,rfl,result⟩
    · omega
    · omega
  · omega
  · omega

theorem first228_phase59_prefix911_prefix111214_fourth_cases
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R) :
    ∃ c C, R=c::C ∧ (c=9 ∨ c=10 ∨ c=12) := by
  obtain ⟨b,c,B,C,bB,bC,h49,h50,hR,hcases⟩ :=
    first228_phase59_prefix911_prefix111214_fourth_sources Q h k T R h59 h50word
  exact ⟨c,C,hR,by omega⟩

#print axioms first228_phase59_prefix911_prefix111214_fourth_sources
#print axioms first228_phase59_prefix911_prefix111214_fourth_cases
end N228ClosingPrefix85
