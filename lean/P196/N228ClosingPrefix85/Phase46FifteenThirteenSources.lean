import P196.N228ClosingPrefix85.Phase44EarlierSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-! Direct phase48..50 carry contradiction for the original phase50 prefix15,13.
The earlier unused predecessor classification remains preserved in the failed
source23 record. All retained theorem statements and proof bodies are exact. -/

private theorem remaining1513_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::B)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem remaining1513_predecessor_tail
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

private theorem remaining1513_phase48_third_upper
    (a b w r : Nat) (F G : List Nat)
    (h48 : Accept closing48 (a::b::w::F) (7::6::r::G))
    (hab : (a=5 ∧ b=10) ∨ (a=14 ∧ (b=1 ∨ b=10))) :
    r≤11 := by
  have hw : w≤18 := h48.1 w (by simp)
  have bF : bounded F := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hq : (w+exitCarry F.reverse 1)/10=0 ∨
      (w+exitCarry F.reverse 1)/10=1 := by omega
  have hp := remaining1513_prefix_three closing48 a b w 7 6 r F G rfl h48
  have hd := congrArg (List.drop 2) hp
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · rcases hq with hq|hq
    all_goals
      simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
      omega
  · rcases hb with rfl|rfl
    all_goals
      rcases hq with hq|hq
    all_goals
      simp [prefixFrame,closing48,digits,exitCarry,hq] at hd
      omega

private theorem remaining1513_phase49_third
    (r s : Nat) (G T : List Nat)
    (h49 : Accept closing49 (7::6::r::G) (15::13::s::T))
    (hG : exitCarry (r::G).reverse 0=1) :
    r%10+(r+exitCarry G.reverse 0)%10=s := by
  have hq : (r+exitCarry G.reverse 0)/10=1 := by
    simpa only [high_cons] using hG
  have hp := remaining1513_prefix_three closing49 7 6 r 15 13 s G T rfl h49
  have hd := congrArg (List.drop 2) hp
  simpa [prefixFrame,closing49,f5,digits,exitCarry,hq] using hd

private theorem remaining1513_phase50_third
    (s t : Nat) (T U : List Nat)
    (h50 : Accept closing50 (15::13::s::T) (7::10::t::U)) :
    (s+1)%10+3+(s+exitCarry T.reverse 1)/10=t := by
  have hs : s≤18 := h50.1 s (by simp)
  have bT : bounded T := fun x hx => h50.1 x (by simp [hx])
  have hk : exitCarry T.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bT x (List.mem_reverse.mp hx))
  have hq : (s+exitCarry T.reverse 1)/10=0 ∨
      (s+exitCarry T.reverse 1)/10=1 := by omega
  have hp := remaining1513_prefix_three closing50 15 13 s 7 10 t T U rfl h50
  have hd := congrArg (List.drop 2) hp
  rcases hq with hq|hq
  all_goals simpa [prefixFrame,closing50,digits,exitCarry,hq,Nat.add_assoc] using hd

private theorem remaining1513_middle_scalar
    (r s t n p q : Nat) (hr : r≤11) (hn : n≤1) (hp : p≤1) (hq : q≤1)
    (hG : (r+n)/10=1)
    (h49 : r%10+(r+n)%10=s)
    (h50 : (s+1)%10+3+(s+p)/10=t)
    (hU : (t+q)/10=1) : False := by
  have hrc : r=9 ∨ r=10 ∨ r=11 := by omega
  have hnc : n=0 ∨ n=1 := by omega
  have hpc : p=0 ∨ p=1 := by omega
  rcases hrc with rfl|rfl|rfl
  all_goals rcases hnc with rfl|rfl
  all_goals simp at hG h49
  all_goals subst s
  all_goals rcases hpc with rfl|rfl
  all_goals simp at h50
  all_goals subst t
  all_goals omega

/-- The three original phase48 source pairs for phase50 prefix15,13
force a phase49 third cell at most11. The actual reverse carries at
phases49 and51 then conflict after the complete phase50 transition.
Nonempty tails follow from the phase51 carry and accepted lengths. -/
theorem phases48_to50_prefix1513_carry_conflict
    (a b : Nat) (F G T U : List Nat) (bU : bounded U)
    (hab : (a=5 ∧ b=10) ∨ (a=14 ∧ (b=1 ∨ b=10)))
    (h48 : Accept closing48 (a::b::F) (7::6::G))
    (h49 : Accept closing49 (7::6::G) (15::13::T))
    (h50 : Accept closing50 (15::13::T) (7::10::U))
    (hG : exitCarry G.reverse 0=1)
    (hU : exitCarry U.reverse 0=1) : False := by
  obtain ⟨t,U0,rfl⟩ : ∃ t U0, U=t::U0 := by
    cases U with
    | nil => simp [exitCarry] at hU
    | cons t U0 => exact ⟨t,U0,rfl⟩
  obtain ⟨s,T0,rfl⟩ := remaining1513_predecessor_tail
    closing50 15 13 7 10 t T U0 (by decide) h50
  obtain ⟨r,G0,rfl⟩ := remaining1513_predecessor_tail
    closing49 7 6 15 13 s G T0 (by decide) h49
  obtain ⟨w,F0,rfl⟩ := remaining1513_predecessor_tail
    closing48 a b 7 6 r F G0 (by decide) h48
  have hr := remaining1513_phase48_third_upper a b w r F0 G0 h48 hab
  have bG0 : bounded G0 := fun x hx => h49.1 x (by simp [hx])
  have bT0 : bounded T0 := fun x hx => h50.1 x (by simp [hx])
  have bU0 : bounded U0 := fun x hx => bU x (by simp [hx])
  have hn : exitCarry G0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bG0 x (List.mem_reverse.mp hx))
  have hp : exitCarry T0.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bT0 x (List.mem_reverse.mp hx))
  have hq : exitCarry U0.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bU0 x (List.mem_reverse.mp hx))
  have hg : (r+exitCarry G0.reverse 0)/10=1 := by
    simpa only [high_cons] using hG
  have hu : (t+exitCarry U0.reverse 0)/10=1 := by
    simpa only [high_cons] using hU
  exact remaining1513_middle_scalar r s t
    (exitCarry G0.reverse 0) (exitCarry T0.reverse 1) (exitCarry U0.reverse 0)
    hr hn hp hq hg
    (remaining1513_phase49_third r s G0 T0 h49 hG)
    (remaining1513_phase50_third s t T0 U0 h50) hu

/-- An original phase53 prefix9,7 excludes phase50 prefix15,13.
All three physical edges and both suffix carries belong to the same Q
and the same independent Fin3 lap. -/
theorem first228_phase53_prefix97_no_phase50_prefix1513
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (V T : List Nat)
    (h53 : Q ((76*k.val+205)%228)=9::7::V) :
    Q ((76*k.val+202)%228)≠15::13::T := by
  intro h50
  obtain ⟨a,b,c,d,F,G,bF,bG,h48word,h49word,e48,e49,hcases⟩ :=
    first228_phase50_remaining_earlier_sources Q h k T 15 13 h50
      (Or.inr (Or.inl ⟨rfl,rfl⟩))
  rcases hcases with hother|hmid|hother
  · omega
  · rcases hmid with ⟨hx,hy,rfl,rfl,hGcarry,hab⟩
    obtain ⟨F1,G1,H1,a1,b1,bF1,bG1,bH1,hword,hfuture⟩ :=
      first228_phase53_prefix97_phase50_sources Q h k V h53
    have hab1 : a1=15 ∧ b1=13 := by
      have hw := hword.symm.trans h50
      simp only [List.cons.injEq] at hw
      exact ⟨hw.1,hw.2.1⟩
    rcases hfuture with ⟨h52,h51,hcarry,ha,hb⟩|
        ⟨h52,h51,hcarry,ha,hb⟩|⟨h52,h51,hcarry,hpair⟩
    · omega
    · let s : Nat := (76*k.val+202)%228
      have hk : k.val<3 := k.isLt
      have hs : s<228 := Nat.mod_lt _ (by decide)
      have hs1 : s+1<228 := by dsimp [s]; omega
      have hm0 : s%76=50 := by dsimp [s]; omega
      have hr1 : (76*k.val+203)%228=s+1 := by dsimp [s]; omega
      have hl := (literal_first228_iff_original Q).mpr h
      have he : Accept closing50 (Q s) (Q (s+1)) := by
        simpa only [hm0,table50,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
          using hl s hs
      have ht50 : Q s=15::13::T := by simpa only [s] using h50
      have ht51 : Q (s+1)=7::10::G1 := by simpa only [hr1] using h51
      have e50 : Accept closing50 (15::13::T) (7::10::G1) := by
        simpa only [ht50,ht51] using he
      exact phases48_to50_prefix1513_carry_conflict
        a b F G T G1 bG1 hab e48 e49 e50 hGcarry hcarry
    · omega
  · omega

/-- On the original phase59 prefix9,11 route, phase50 prefix15,13
is impossible. The route hypothesis is retained explicitly. -/
theorem first228_phase59_prefix911_no_phase50_prefix1513
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (V T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::V) :
    Q ((76*k.val+202)%228)≠15::13::T := by
  obtain ⟨u,v,z,J,D,bJ,bD,h55,h54,h53,hcases,hrest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k V h59
  exact first228_phase53_prefix97_no_phase50_prefix1513 Q h k (z::D) T h53

#print axioms phases48_to50_prefix1513_carry_conflict
#print axioms first228_phase53_prefix97_no_phase50_prefix1513
#print axioms first228_phase59_prefix911_no_phase50_prefix1513
end N228ClosingPrefix85
