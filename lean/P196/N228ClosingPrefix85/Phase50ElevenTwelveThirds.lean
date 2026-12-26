import P196.N228ClosingPrefix85.Phase42Prefix71Exclusion

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem eleven_twelve_scalar50_pieces
    (c g k : Nat) (hcmin : 4≤c) (hc : c≤18) (hk : k≤1)
    (h50 : (c+1)%10+2+(c+k)/10=g) :
    (c≤8 ∧ g=c+3) ∨ (c=9 ∧ g=2+k) ∨ (10≤c ∧ c=g+6) := by
  by_cases hlo : c≤8
  · have ha : c+1<10 := by
      clear h50
      omega
    have hb : c+k<10 := by
      clear h50
      omega
    rw [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt hb] at h50
    exact Or.inl ⟨hlo, by omega⟩
  · by_cases hmid : c=9
    · subst c
      have hq : (9+k)/10=k := by
        have hbits : k=0 ∨ k=1 := by omega
        rcases hbits with rfl | rfl <;> decide
      exact Or.inr (Or.inl ⟨rfl, by simpa [hq] using h50.symm⟩)
    · have hhi : 10≤c := by
        clear h50
        omega
      have ha : (c+1)/10=1 := by
        clear h50
        omega
      have hb : (c+k)/10=1 := by
        clear h50
        omega
      have hr := Nat.mod_add_div (c+1) 10
      rw [ha] at hr
      rw [hb] at h50
      exact Or.inr (Or.inr ⟨hhi, by omega⟩)

private theorem eleven_twelve_scalar51_linear
    (g u l : Nat) (hG : (g+l)/10=0)
    (h51 : g%10+(g+l)%10=u) :
    g+(g+l)=u := by
  have hrem : (g+l)%10=g+l := by
    simpa [hG] using Nat.mod_add_div (g+l) 10
  have hgl : g+l<10 := by
    simpa [hrem] using (Nat.mod_lt (g+l) (by decide : 0<10))
  have hg : g<10 := by
    clear hG hrem h51
    omega
  simpa only [Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hgl] using h51

private theorem eleven_twelve_scalar52_values
    (u z m : Nat) (hu : u≤18) (hm : m≤1)
    (h52 : (u+1)%10+(u+m)/10=z)
    (hz : z=3 ∨ z=4 ∨ z=7 ∨ z=8) :
    (u=2 ∧ z=3) ∨ (u=3 ∧ z=4) ∨
    (u=6 ∧ z=7) ∨ (u=7 ∧ z=8) ∨
    (u=11 ∧ z=3) ∨ (u=12 ∧ z=4) ∨
    (u=15 ∧ z=7) ∨ (u=16 ∧ z=8) := by
  by_cases hlo : u≤8
  · have ha : u+1<10 := by
      clear h52 hz
      omega
    have hb : u+m<10 := by
      clear h52 hz
      omega
    rw [Nat.mod_eq_of_lt ha, Nat.div_eq_of_lt hb] at h52
    simp only [Nat.add_zero] at h52
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨by omega, rfl⟩
    · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))
  · by_cases hmid : u=9
    · subst u
      have hq : (9+m)/10≤1 := by
        clear h52 hz
        omega
      simp only [show (9+1)%10=0 by decide, Nat.zero_add] at h52
      omega
    · have hhi : 10≤u := by
        clear h52 hz
        omega
      have ha : (u+1)/10=1 := by
        clear h52 hz
        omega
      have hb : (u+m)/10=1 := by
        clear h52 hz
        omega
      have hr := Nat.mod_add_div (u+1) 10
      rw [ha] at hr
      rw [hb] at h52
      have hlin : u=z+8 := by
        clear hz
        omega
      clear h52 hr ha hb
      rcases hz with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))))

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
  have hc_cases := eleven_twelve_scalar50_pieces c g k hcmin hc hk h50
  have hlin := eleven_twelve_scalar51_linear g u l hG h51
  have hu_cases := eleven_twelve_scalar52_values u z m hu hm h52 hz
  clear hG h50 h51 h52 hz hc hu hm
  have hgmin : 2≤g := by
    clear hu_cases hlin hl
    rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
  rcases hu_cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · omega
  · omega
  · have hp : g=3 ∧ l=0 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc9 : c=9 ∧ k=1 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc9 with ⟨rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inl
      ⟨rfl,rfl,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩))
  · have hp : g=3 ∧ l=1 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc9 : c=9 ∧ k=1 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc9 with ⟨rfl,rfl⟩
    exact Or.inr (Or.inr (Or.inl
      ⟨rfl,rfl,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩))
  · have hp : g=5 ∧ l=1 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc11 : c=11 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc11 with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)))
  · have hp : g=6 ∧ l=0 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc12 : c=12 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc12 with rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩))))
  · have hp : g=7 ∧ l=1 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc47 : c=4 ∨ c=13 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc47 with rfl | rfl
    · exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)))))
  · have hp : g=8 ∧ l=0 := by
      clear hc_cases hk hgmin
      omega
    rcases hp with ⟨rfl,rfl⟩
    have hc58 : c=5 ∨ c=14 := by
      rcases hc_cases with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega
    rcases hc58 with rfl | rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩)
    · right; right; right; right; right; right
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Five complete actual edges restrict the third phase50 coefficient
and retain its correlated phase51/52/53 coefficients and suffix carries.
No finite enumeration or assumption on the final tail length is used. -/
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

private theorem eleven_twelve_five_phase46_head1515_inverse
    (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+k)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=15) :
    (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      (a.val+1)%10+6+(a.val+(b.val+k.val)/10)/10=15 →
      (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=15 →
      (a.val=8 ∨ a.val=17) ∧ (b.val=7 ∨ b.val=16) := by
    decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem eleven_twelve_five_phase46_third14_inverse
    (c k : Nat) (hc : c≤18) (hk : k≤1) :
    (c%10+(7+(c+k)/10)%10=14 → c=7 ∨ c=16) ∧
    ((c+1)%10+(16+(c+k)/10)%10=14 → c=7 ∨ c=16) := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      (c.val%10+(7+(c.val+k.val)/10)%10=14 → c.val=7 ∨ c.val=16) ∧
      ((c.val+1)%10+(16+(c.val+k.val)/10)%10=14 → c.val=7 ∨ c.val=16) := by
    decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩

private theorem eleven_twelve_five_phase47_high_inverse
    (a k : Nat) (ha : a≤18) (hk : k≤1) :
    ((a+k)/10=1 → (a+1)%10+(a+k)%10=12 → a=15 ∧ k=1) ∧
    ((a+k)/10=1 → (a+1)%10+(a+k)%10=9 → a=14 ∧ k=0) := by
  have hf : ∀ a : Fin 19, ∀ k : Fin 2,
      ((a.val+k.val)/10=1 →
        (a.val+1)%10+(a.val+k.val)%10=12 → a.val=15 ∧ k.val=1) ∧
      ((a.val+k.val)/10=1 →
        (a.val+1)%10+(a.val+k.val)%10=9 → a.val=14 ∧ k.val=0) := by
    decide +kernel
  exact hf ⟨a,by omega⟩ ⟨k,by omega⟩

/-- A complete phase46 edge producing prefix15,15,14 has fourth cell at least6. -/
private theorem eleven_twelve_five_phase46_fourth_lower
    (P U : List Nat) (u : Nat)
    (h46 : Accept closing46 P (15::15::14::u::U)) : 6≤u := by
  have hn := accepted_length closing46 P (15::15::14::u::U) (by decide) h46
  obtain ⟨a,b,c,d,V,rfl⟩ : ∃ a b c d V, P=a::b::c::d::V := by
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c P =>
          cases P with
          | nil => simp at hn
          | cons d V => exact ⟨a,b,c,d,V,rfl⟩
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have hd : d≤18 := h46.1 d (by simp)
  have bV : bounded V := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry V.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bV x (List.mem_reverse.mp hx))
  have hq3 : (d+exitCarry V.reverse 0)/10≤1 := by omega
  have hq2 : (c+(d+exitCarry V.reverse 0)/10)/10≤1 := by omega
  have hq1 : (b+(c+(d+exitCarry V.reverse 0)/10)/10)/10≤1 := by omega
  have hq0 :
      (a+(b+(c+(d+exitCarry V.reverse 0)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+exitCarry V.reverse 0)/10)/10)/10)/10=1 := by omega
  have hp := eleven_twelve_prefix_four closing46
    a b c d 15 15 14 u V U rfl h46
  have hp' :
      [(a+1)%10+(6+(a+(b+(c+(d+exitCarry V.reverse 0)/10)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry V.reverse 0)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry V.reverse 0)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry V.reverse 0)/10)%10]
        =[15,15,14,u] := by
    rcases hq0 with hq0|hq0
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,hq0] using hp
  simp only [List.cons.injEq] at hp'
  have h0 := hp'.1
  have h1 := hp'.2.1
  have h2 := hp'.2.2.1
  have h3 := hp'.2.2.2.1
  have hac : (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧ (c=7 ∨ c=16) := by
    obtain ⟨aa,bb⟩ := eleven_twelve_five_phase46_head1515_inverse
      a b ((c+(d+exitCarry V.reverse 0)/10)/10) ha hb hq2
      (by simpa only [Nat.add_assoc] using h0) h1
    refine ⟨aa,bb,?_⟩
    rcases bb with rfl|rfl
    · apply (eleven_twelve_five_phase46_third14_inverse
        c ((d+exitCarry V.reverse 0)/10) hc hq3).1
      rcases aa with rfl|rfl
      all_goals simpa using h2
    · apply (eleven_twelve_five_phase46_third14_inverse
        c ((d+exitCarry V.reverse 0)/10) hc hq3).2
      rcases aa with rfl|rfl
      all_goals simpa using h2
  have hdq : (d+exitCarry V.reverse 0)/10=0 ∨
      (d+exitCarry V.reverse 0)/10=1 := by omega
  rcases hac with ⟨ha,hb,hc⟩
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
  all_goals rcases hdq with hdq|hdq
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,hdq,Nat.reduceMod] at h3
  all_goals omega

/-- The actual high-input gate at47 and the preceding complete edge exclude
a phase48 prefix12,12,9 whose fourth cell is at most6. -/
private theorem eleven_twelve_five_no_head_twelve
    (P R A : List Nat) (a4 : Nat) (ha4 : a4≤6)
    (h46 : Accept closing46 P R)
    (h47 : Accept closing47 R (12::12::9::a4::A)) : False := by
  have hn := accepted_length closing47 R (12::12::9::a4::A) (by decide) h47
  obtain ⟨p,q,r,u,U,rfl⟩ : ∃ p q r u U, R=p::q::r::u::U := by
    cases R with
    | nil => simp at hn
    | cons p R =>
      cases R with
      | nil => simp at hn
      | cons q R =>
        cases R with
        | nil => simp at hn
        | cons r R =>
          cases R with
          | nil => simp at hn
          | cons u U => exact ⟨p,q,r,u,U,rfl⟩
  have hp : p≤18 := h47.1 p (by simp)
  have hq : q≤18 := h47.1 q (by simp)
  have hr : r≤18 := h47.1 r (by simp)
  have hu : u≤18 := h47.1 u (by simp)
  have bU : bounded U := fun x hx => h47.1 x (by simp [hx])
  have hk : exitCarry U.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bU x (List.mem_reverse.mp hx))
  have hhi : exitCarry (p::q::r::u::U).reverse 0=1 := by
    have hbnd : exitCarry (p::q::r::u::U).reverse 0≤1 :=
      exit_bound _ 0 (by decide)
        (fun x hx => h47.1 x (List.mem_reverse.mp hx))
    have hg := h47.2.1
    change (if exitCarry (p::q::r::u::U).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (p::q::r::u::U).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hqhi :
      (p+(q+(r+(u+exitCarry U.reverse 0)/10)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hw := eleven_twelve_prefix_four closing47
    p q r u 12 12 9 a4 U A rfl h47
  have hw' :
      [(p+1)%10+(p+(q+(r+(u+exitCarry U.reverse 0)/10)/10)/10)%10,
       (q+(p+1)/10)%10+(q+(r+(u+exitCarry U.reverse 0)/10)/10)%10,
       (r+(q+(p+1)/10)/10)%10+(r+(u+exitCarry U.reverse 0)/10)%10,
       (u+(r+(q+(p+1)/10)/10)/10)%10+(u+exitCarry U.reverse 0)%10]
        =[12,12,9,a4] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hw
  simp only [List.cons.injEq] at hw'
  have h0 := hw'.1
  have h1 := hw'.2.1
  have h2 := hw'.2.2.1
  have h3 := hw'.2.2.2.1
  have hq3 : (u+exitCarry U.reverse 0)/10≤1 := by omega
  have hq2 : (r+(u+exitCarry U.reverse 0)/10)/10≤1 := by omega
  have hq1 : (q+(r+(u+exitCarry U.reverse 0)/10)/10)/10≤1 := by omega
  have hshape : p=15 ∧ q=15 ∧ r=14 ∧ (u+exitCarry U.reverse 0)/10=0 := by
    obtain ⟨hp15,hqone⟩ := (eleven_twelve_five_phase47_high_inverse
      p ((q+(r+(u+exitCarry U.reverse 0)/10)/10)/10) hp hq1).1 hqhi h0
    have h1' : (q+1)%10+(q+(r+(u+exitCarry U.reverse 0)/10)/10)%10=12 := by
      simpa only [hp15,Nat.reduceAdd,Nat.reduceDiv] using h1
    obtain ⟨hq15,hrone⟩ := (eleven_twelve_five_phase47_high_inverse
      q ((r+(u+exitCarry U.reverse 0)/10)/10) hq hq2).1 hqone h1'
    have h2' : (r+1)%10+(r+(u+exitCarry U.reverse 0)/10)%10=9 := by
      simpa only [hp15,hq15,Nat.reduceAdd,Nat.reduceDiv] using h2
    obtain ⟨hr14,huzero⟩ := (eleven_twelve_five_phase47_high_inverse
      r ((u+exitCarry U.reverse 0)/10) hr hq3).2 hrone h2'
    exact ⟨hp15,hq15,hr14,huzero⟩
  obtain ⟨rfl,rfl,rfl,huzero⟩ := hshape
  have hulower := eleven_twelve_five_phase46_fourth_lower P U u h46
  have heq : (u+1)%10+(u+exitCarry U.reverse 0)%10=a4 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using h3
  have humod : (u+exitCarry U.reverse 0)%10=u+exitCarry U.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  rw [humod] at heq
  have ud := Nat.mod_add_div (u+1) 10
  have uq : (u+1)/10=0 ∨ (u+1)/10=1 := by omega
  rcases uq with uq|uq
  all_goals rw [uq] at ud
  all_goals omega

/-- At the coefficient5 lane, actual reverse carry0 at phase51 already
bounds the fourth phase48 cell; no equal-lap assumption is used. -/
private theorem eleven_twelve_five_phase48_head_small
    (a b v a4 b4 c4 d4 : Nat) (A B C D : List Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h48 : Accept closing48 (a::b::v::a4::A) (5::6::2::b4::B))
    (h49 : Accept closing49 (5::6::2::b4::B) (11::12::5::c4::C))
    (h50 : Accept closing50 (11::12::5::c4::C) (3::5::8::d4::D))
    (hB : exitCarry (b4::B).reverse 0=1)
    (hD : exitCarry (d4::D).reverse 0=0) : a4≤6 := by
  obtain ⟨rfl,rfl,hA⟩ :=
    eleven_twelve_phase48_third_two_data a b v (a4::A) (b4::B) hab h48
  have ha : a=3 ∨ a=12 := by omega
  have ba : a4≤18 := h48.1 a4 (by simp)
  have bb : b4≤18 := h49.1 b4 (by simp)
  have bc : c4≤18 := h50.1 c4 (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have bB : bounded B := fun x hx => h49.1 x (by simp [hx])
  have bC : bounded C := fun x hx => h50.1 x (by simp [hx])
  have hkA : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have hkC : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have hqA : (a4+exitCarry A.reverse 1)/10=0 := by
    simpa only [high_cons] using hA
  have hqB : (b4+exitCarry B.reverse 0)/10=1 := by
    simpa only [high_cons] using hB
  have hqD : (d4+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hD
  have hp48 := eleven_twelve_prefix_four closing48
    a 12 9 a4 5 6 2 b4 A B rfl h48
  have hd48 := congrArg (List.drop 3) hp48
  have heq48 : (a4+1)%10+9=b4 := by
    rcases ha with rfl|rfl
    all_goals simpa [prefixFrame,closing48,digits,exitCarry,hqA] using hd48
  have hp49 := eleven_twelve_prefix_four closing49
    5 6 2 b4 11 12 5 c4 B C rfl h49
  have hd49 := congrArg (List.drop 3) hp49
  have heq49 : b4%10+(b4+exitCarry B.reverse 0)%10=c4 := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,hqB] using hd49
  have hqC : (c4+exitCarry C.reverse 1)/10=0 ∨
      (c4+exitCarry C.reverse 1)/10=1 := by omega
  have hp50 := eleven_twelve_prefix_four closing50
    11 12 5 c4 3 5 8 d4 C D rfl h50
  have hd50 := congrArg (List.drop 3) hp50
  have heq50 : c4%10+5+(c4+exitCarry C.reverse 1)/10=d4 := by
    rcases hqC with hqC|hqC
    all_goals
      simpa [prefixFrame,closing50,digits,exitCarry,hqC,Nat.add_assoc] using hd50
  omega

/-- Five consecutive complete edges46--50 force the phase48 head3 in
the phase50 coefficient5 lane, together with a small nonempty actual tail. -/
theorem phases46_to50_prefix11125_source_head_three
    (P R A B C D : List Nat) (a b v : Nat)
    (hab : (a=3 ∧ b=12) ∨ (a=12 ∧ (b=3 ∨ b=12)))
    (h46 : Accept closing46 P R)
    (h47 : Accept closing47 R (a::b::v::A))
    (h48 : Accept closing48 (a::b::v::A) (5::6::2::B))
    (h49 : Accept closing49 (5::6::2::B) (11::12::5::C))
    (h50 : Accept closing50 (11::12::5::C) (3::5::8::D))
    (hB : exitCarry B.reverse 0=1)
    (hD : exitCarry D.reverse 0=0) :
    a=3 ∧ b=12 ∧ v=9 ∧
      ∃ a4 A0, A=a4::A0 ∧ a4≤6 ∧ exitCarry A.reverse 1=0 := by
  obtain ⟨hb,hv,hA⟩ :=
    eleven_twelve_phase48_third_two_data a b v A B hab h48
  obtain rfl := hb
  obtain rfl := hv
  have ha : a=3 ∨ a=12 := by omega
  obtain ⟨b4,B0,rfl⟩ : ∃ b4 B0, B=b4::B0 := by
    cases B with
    | nil => simp [exitCarry] at hB
    | cons b4 B0 => exact ⟨b4,B0,rfl⟩
  obtain ⟨a4,A0,rfl⟩ := eleven_twelve_three_cell_predecessor_tail
    closing48 a 12 9 5 6 2 b4 A B0 (by decide) h48
  have hlen49 := accepted_length closing49
    (5::6::2::b4::B0) (11::12::5::C) (by decide) h49
  obtain ⟨c4,C0,rfl⟩ : ∃ c4 C0, C=c4::C0 := by
    cases C with
    | nil => simp at hlen49
    | cons c4 C0 => exact ⟨c4,C0,rfl⟩
  have hlen50 := accepted_length closing50
    (11::12::5::c4::C0) (3::5::8::D) (by decide) h50
  obtain ⟨d4,D0,rfl⟩ : ∃ d4 D0, D=d4::D0 := by
    cases D with
    | nil => simp at hlen50
    | cons d4 D0 => exact ⟨d4,D0,rfl⟩
  have hsmall := eleven_twelve_five_phase48_head_small
    a 12 9 a4 b4 c4 d4 A0 B0 C0 D0 hab h48 h49 h50 hB hD
  have ha3 : a=3 := by
    rcases ha with ha|ha
    · exact ha
    · subst a
      exact False.elim
        (eleven_twelve_five_no_head_twelve P R A0 a4 hsmall h46 h47)
  exact ⟨ha3,rfl,rfl,a4,A0,rfl,hsmall,hA⟩

/-- On each original Fin3 lap, the phase59 prefix9,11 route with phase50
prefix11,12,5 has actual phase48 prefix3,12,9 and a nonempty fourth cell≤6. -/
theorem first228_phase59_prefix911_prefix11125_earlier_head
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ a4 A0, bounded A0 ∧ a4≤6 ∧
      Q ((76*k.val+200)%228)=3::12::9::a4::A0 ∧
      exitCarry (a4::A0).reverse 1=0 := by
  obtain ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
      h48word,h49word,h50word,h51word,h52word,h53word,hR,hab,
      hBcarry,hDcarry,hFlow,hFcase,e48,e49,e50,e51,e52,
      hwmin,hcw,hcmin,hcases⟩ :=
    first228_phase59_prefix911_prefix1112_third_cases Q h k T (5::R) h59 h50
  have hc5 : c=5 := by
    simp only [List.cons.injEq] at hR
    exact hR.1.symm
  obtain rfl := hc5
  have h5 : g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0 := by omega
  obtain ⟨rfl,rfl,rfl,hDzero⟩ := h5
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have h2 : w=2 ∧ exitCarry B.reverse 0=1 := by omega
  obtain ⟨rfl,hBone⟩ := h2
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have e46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have e47' : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have htarget : Q (s+2)=a::b::v::A := by
    simpa only [hr2] using h48word
  have e47 : Accept closing47 (Q (s+1)) (a::b::v::A) := by
    simpa only [htarget] using e47'
  obtain ⟨ha,hb,hv,a4,A0,hAtail,hsmall,hAcarry⟩ :=
    phases46_to50_prefix11125_source_head_three
      (Q s) (Q (s+1)) A B C D a b v hab e46 e47 e48 e49 e50 hBone hDzero
  refine ⟨a4,A0,?_,hsmall,?_,?_⟩
  · intro x hx
    apply bA x
    simp [hAtail,hx]
  · simpa only [ha,hb,hv,hAtail] using h48word
  · simpa only [hAtail] using hAcarry

#print axioms phases46_to50_prefix11125_source_head_three
#print axioms first228_phase59_prefix911_prefix11125_earlier_head

/-! The c14 route must use the earlier phase46/47 edges. Its local
five-edge witness cannot extend through a phase48 head3 predecessor. -/

private theorem fourteen_phase46_115_third_scalar
    (a b c k z : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+k)/10)/10)/10=11)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=5)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=z) :
    z≤11 := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  have hm : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  have db := Nat.mod_add_div (b+(a+1)/10) 10
  have hbpair : b=1 ∨ b=10 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr <;>
      rcases he with he|he <;> rcases hm with hm|hm
    all_goals rw [hl] at da
    all_goals rw [he] at ea
    all_goals rw [hm] at db
    all_goals omega
  rcases hbpair with rfl|rfl
  · have hm0 : (1+(a+1)/10)/10=0 := by omega
    have hbsmall : 1+(c+k)/10<10 := by omega
    rw [hm0,Nat.add_zero,Nat.mod_eq_of_lt hbsmall] at h2
    have hmC : c%10<10 := Nat.mod_lt _ (by decide)
    omega
  · have hm1 : (10+(a+1)/10)/10=1 := by omega
    have hbmod : (10+(c+k)/10)%10=(c+k)/10 := by omega
    rw [hm1,hbmod] at h2
    have hmC : (c+1)%10<10 := Nat.mod_lt _ (by decide)
    omega

private theorem fourteen_phase46_prefix115_third_upper
    (A T : List Nat) (z : Nat)
    (h46 : Accept closing46 A (11::5::z::T)) : z≤11 := by
  have hn := accepted_length closing46 A (11::5::z::T) (by decide) h46
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have bF : bounded F := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing46 a b c 11 5 z F T rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10]=[11,5,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,he,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact fourteen_phase46_115_third_scalar a b c (exitCarry F.reverse 0) z
    ha hb hc hk hp1.1 hp1.2.1 hp1.2.2.1

private theorem fourteen_phase47_312_source_scalar
    (a b c k v : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hhi : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=3)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=12)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=v)
    (hv : v=4 ∨ v=13) : a=11 ∧ b=5 ∧ 12≤c := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hhi] at ea
  have ha11 : a=11 ∧ (b+(c+k)/10)/10=0 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at da
    all_goals omega
  obtain ⟨rfl,hr0⟩ := ha11
  have hbsmall : b+(c+k)/10<10 := by omega
  have hbform : (b+1)%10+b+(c+k)/10=12 := by
    simpa [Nat.mod_eq_of_lt hbsmall,Nat.add_assoc] using h1
  have db := Nat.mod_add_div (b+1) 10
  have bl : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hb5 : b=5 ∧ (c+k)/10=1 := by
    rcases bl with bl|bl
    all_goals rw [bl] at db
    all_goals omega
  obtain ⟨rfl,hq1⟩ := hb5
  have hcform : c%10+(c+k)%10=v := by simpa using h2
  have dc := Nat.mod_add_div c 10
  have ec := Nat.mod_add_div (c+k) 10
  rw [hq1] at ec
  have cq : c/10=0 ∨ c/10=1 := by omega
  refine ⟨rfl,rfl,?_⟩
  rcases cq with cq|cq
  all_goals rw [cq] at dc
  all_goals rcases hv with hv|hv
  all_goals omega

/-- Two complete actual predecessor edges exclude both c14-compatible
phase48 triples headed by3, independently of the remaining tail length. -/
theorem phases46_47_no_prefix312_four_or_thirteen
    (A B T : List Nat) (v : Nat)
    (h46 : Accept closing46 A B)
    (h47 : Accept closing47 B (3::12::v::T))
    (hv : v=4 ∨ v=13) : False := by
  have hn := accepted_length closing47 B (3::12::v::T) (by decide) h47
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, B=a::b::c::F := by
    cases B with
    | nil => simp at hn
    | cons a B =>
      cases B with
      | nil => simp at hn
      | cons b B =>
        cases B with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have hc : c≤18 := h47.1 c (by simp)
  have bF : bounded F := fun x hx => h47.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hh : exitCarry (a::b::c::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => h47.1 x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::F).reverse 0=1 := by
    have hg := h47.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hhigh : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := eleven_twelve_prefix_three closing47 a b c 3 12 v F T rfl h47
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[3,12,v] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨rfl,rfl,hc12⟩ := fourteen_phase47_312_source_scalar
    a b c (exitCarry F.reverse 0) v ha hb hc hk hhigh
    hp1.1 hp1.2.1 hp1.2.2.1 hv
  have hc11 := fourteen_phase46_prefix115_third_upper A F c h46
  omega

/-- This exclusion is on the original Q at each independent Fin3 lap. -/
theorem first228_phase48_no_prefix312_four_or_thirteen
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (v : Nat)
    (h48 : Q ((76*k.val+200)%228)=3::12::v::T)
    (hv : v=4 ∨ v=13) : False := by
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=3::12::v::T := by simpa only [hr2] using h48
  have he47' : Accept closing47 (Q (s+1)) (3::12::v::T) := by
    simpa only [ht] using he47
  exact phases46_47_no_prefix312_four_or_thirteen
    (Q s) (Q (s+1)) T v he46 he47' hv

private theorem eleven_twelve_phase48_third_seven_data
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
  have hp := eleven_twelve_prefix_three closing48 a b v 5 6 7 A B rfl h48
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

/-- The phase50 third14 route cannot use the phase48 head3 predecessor.
The surviving original phase48 word has head12 and third4 or13, with
the same Q and independent Fin3 lap retained throughout. -/
theorem first228_phase59_prefix911_prefix111214_phase48_head12
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::14::R) :
    ∃ b v A, bounded A ∧
      Q ((76*k.val+200)%228)=12::b::v::A ∧
      (b=3 ∨ b=12) ∧ (v=4 ∨ v=13) := by
  obtain ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
      h48word,h49word,h50word,h51word,h52word,h53word,hR,hab,
      hBcarry,hDcarry,hFlow,hFcase,e48,e49,e50,e51,e52,
      hwmin,hcw,hcmin,hcases⟩ :=
    first228_phase59_prefix911_prefix1112_third_cases Q h k T (14::R) h59 h50
  have hc14 : c=14 := by
    simp only [List.cons.injEq] at hR
    exact hR.1.symm
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have h7 : w=7 := by omega
  obtain rfl := h7
  have hv := eleven_twelve_phase48_third_seven_data a b v A B hab e48
  rcases hab with ⟨rfl,rfl⟩|⟨rfl,hb⟩
  · exact False.elim
      (first228_phase48_no_prefix312_four_or_thirteen Q h k A v h48word hv)
  · exact ⟨b,v,A,bA,h48word,hb,hv⟩

#print axioms phases46_47_no_prefix312_four_or_thirteen
#print axioms first228_phase48_no_prefix312_four_or_thirteen
#print axioms first228_phase59_prefix911_prefix111214_phase48_head12

/-! The surviving c14 phase48 head12 route cannot have second3 and
third4: its complete phase47 predecessor would begin15,11,1, while
every complete phase46 target headed15,11 has third coefficient at least2. -/

private theorem fourteen_phase46_1511_third_scalar
    (a b c k z : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+k)/10)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=11)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=z) :
    2≤z := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  have hm : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  have db := Nat.mod_add_div (b+(a+1)/10) 10
  have hbpair : b=3 ∨ b=12 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr <;>
      rcases he with he|he <;> rcases hm with hm|hm
    all_goals rw [hl] at da
    all_goals rw [he] at ea
    all_goals rw [hm] at db
    all_goals omega
  rcases hbpair with rfl|rfl
  · have hm0 : (3+(a+1)/10)/10=0 := by omega
    have hbsmall : 3+(c+k)/10<10 := by omega
    rw [hm0,Nat.add_zero,Nat.mod_eq_of_lt hbsmall] at h2
    omega
  · have hm1 : (12+(a+1)/10)/10=1 := by omega
    have hbmod : (12+(c+k)/10)%10=2+(c+k)/10 := by omega
    rw [hm1,hbmod] at h2
    omega

private theorem fourteen_phase46_prefix1511_third_lower
    (A T : List Nat) (z : Nat)
    (h46 : Accept closing46 A (15::11::z::T)) : 2≤z := by
  have hn := accepted_length closing46 A (15::11::z::T) (by decide) h46
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have bF : bounded F := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing46 a b c 15 11 z F T rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10]=[15,11,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,he,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact fourteen_phase46_1511_third_scalar a b c (exitCarry F.reverse 0) z
    ha hb hc hk hp1.1 hp1.2.1 hp1.2.2.1

private theorem fourteen_phase47_1234_source_scalar
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hhi : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=12)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=3)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=4) :
    a=15 ∧ b=11 ∧ c=1 := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hhi] at ea
  have ha15 : a=15 ∧ (b+(c+k)/10)/10=1 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at da
    all_goals omega
  obtain ⟨rfl,hr1⟩ := ha15
  have hbform : (b+1)%10+(b+(c+k)/10)%10=3 := by simpa using h1
  have db := Nat.mod_add_div (b+1) 10
  have eb := Nat.mod_add_div (b+(c+k)/10) 10
  rw [hr1] at eb
  have bl : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hb11 : b=11 ∧ (c+k)/10=0 := by
    rcases bl with bl|bl
    all_goals rw [bl] at db
    all_goals omega
  obtain ⟨rfl,hq0⟩ := hb11
  have hcsmall : c+k<10 := by omega
  have hcform : (c+1)%10+c+k=4 := by
    simpa [Nat.mod_eq_of_lt hcsmall,Nat.add_assoc] using h2
  have dc := Nat.mod_add_div (c+1) 10
  have cq : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  refine ⟨rfl,rfl,?_⟩
  rcases cq with cq|cq
  all_goals rw [cq] at dc
  all_goals omega

/-- Two complete actual predecessor edges exclude phase48 triple12,3,4
for arbitrary finite physical tails. -/
theorem phases46_47_no_prefix1234
    (A B T : List Nat)
    (h46 : Accept closing46 A B)
    (h47 : Accept closing47 B (12::3::4::T)) : False := by
  have hn := accepted_length closing47 B (12::3::4::T) (by decide) h47
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, B=a::b::c::F := by
    cases B with
    | nil => simp at hn
    | cons a B =>
      cases B with
      | nil => simp at hn
      | cons b B =>
        cases B with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have hc : c≤18 := h47.1 c (by simp)
  have bF : bounded F := fun x hx => h47.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hh : exitCarry (a::b::c::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => h47.1 x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::F).reverse 0=1 := by
    have hg := h47.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hhigh : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := eleven_twelve_prefix_three closing47 a b c 12 3 4 F T rfl h47
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[12,3,4] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨rfl,rfl,rfl⟩ := fourteen_phase47_1234_source_scalar
    a b c (exitCarry F.reverse 0) ha hb hc hk hhigh
    hp1.1 hp1.2.1 hp1.2.2.1
  have bad := fourteen_phase46_prefix1511_third_lower A F 1 h46
  omega

/-- The exclusion concerns the original Q on every independent Fin3 lap. -/
theorem first228_phase48_no_prefix1234
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h48 : Q ((76*k.val+200)%228)=12::3::4::T) : False := by
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=12::3::4::T := by simpa only [hr2] using h48
  have he47' : Accept closing47 (Q (s+1)) (12::3::4::T) := by
    simpa only [ht] using he47
  exact phases46_47_no_prefix1234 (Q s) (Q (s+1)) T he46 he47'

/-- The c14 lane retains only phase48 triples12,3,13 or12,12,4 or12,12,13.
This is a further necessary restriction, not a full exclusion of c14. -/
theorem first228_phase59_prefix911_prefix111214_phase48_three_triples
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::14::R) :
    ∃ b v A, bounded A ∧
      Q ((76*k.val+200)%228)=12::b::v::A ∧
      ((b=3 ∧ v=13) ∨ (b=12 ∧ (v=4 ∨ v=13))) := by
  obtain ⟨b,v,A,bA,hword,hb,hv⟩ :=
    first228_phase59_prefix911_prefix111214_phase48_head12 Q h k T R h59 h50
  rcases hb with rfl|rfl
  · rcases hv with rfl|rfl
    · exact False.elim (first228_phase48_no_prefix1234 Q h k A hword)
    · exact ⟨3,13,A,bA,hword,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨12,v,A,bA,hword,Or.inr ⟨rfl,hv⟩⟩

#print axioms phases46_47_no_prefix1234
#print axioms first228_phase48_no_prefix1234
#print axioms first228_phase59_prefix911_prefix111214_phase48_three_triples

/-! The c5 route retains the entire preceding aligned tail. The phase46
third bound removes the competing source third14; the small fourth output
then bounds the actual phase47 fourth cell between10 and13. -/

private theorem eleven_twelve_five_phase47_complete_aligned (P Z : List Nat)
    (h47 : Accept closing47 P Z) :
    aligned P 1 0=Z ∧ exitCarry P 1=0 := by
  have he : exitCarry P 1≤1 := exit_bound P 1 (by decide) h47.1
  have heCases : exitCarry P 1=0 ∨ exitCarry P 1=1 := by omega
  have hw0 := h47.2.2.1
  have hw : window P 1 0 [5+exitCarry P 1] [] [5]=Z++[10] := by
    rcases heCases with he0|he1
    · simpa [frameWindow,closing47,f1,he0] using hw0
    · simpa [frameWindow,closing47,f1,he1] using hw0
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp at hlast
  have hz : exitCarry P 1=0 := by omega
  refine ⟨?_,hz⟩
  have ha : aligned P 1 0++[10]=Z++[10] := by simpa [hz] using hw
  exact List.append_cancel_right ha

private theorem eleven_twelve_five_phase47_3129_scalar
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hhi : (a+(b+(c+k)/10)/10)/10=1)
    (h0 : (a+1)%10+(a+(b+(c+k)/10)/10)%10=3)
    (h1 : (b+(a+1)/10)%10+(b+(c+k)/10)%10=12)
    (h2 : (c+(b+(a+1)/10)/10)%10+(c+k)%10=9) :
    a=11 ∧ b=5 ∧ (c=9 ∨ c=14) ∧ k=1 := by
  have hq : (c+k)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
  rw [hhi] at ea
  have ha11 : a=11 ∧ (b+(c+k)/10)/10=0 := by
    rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at da
    all_goals omega
  obtain ⟨rfl,hr0⟩ := ha11
  have hbsmall : b+(c+k)/10<10 := by omega
  have hbform : (b+1)%10+b+(c+k)/10=12 := by
    simpa [Nat.mod_eq_of_lt hbsmall,Nat.add_assoc] using h1
  have db := Nat.mod_add_div (b+1) 10
  have bl : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hb5 : b=5 ∧ (c+k)/10=1 := by
    rcases bl with bl|bl
    all_goals rw [bl] at db
    all_goals omega
  obtain ⟨rfl,hq1⟩ := hb5
  have hcform : c%10+(c+k)%10=9 := by simpa using h2
  have dc := Nat.mod_add_div c 10
  have ec := Nat.mod_add_div (c+k) 10
  rw [hq1] at ec
  have cq : c/10=0 ∨ c/10=1 := by omega
  have hcdata : (c=9 ∨ c=14) ∧ k=1 := by
    rcases cq with cq|cq
    all_goals rw [cq] at dc
    all_goals omega
  exact ⟨rfl,rfl,hcdata.1,hcdata.2⟩

/-- The c5-compatible small fourth cell fixes the preceding three cells
and retains the complete aligned tail with both actual exit carries. -/
theorem phases46_47_prefix3129_small_fourth_sources
    (P R A0 : List Nat) (a4 : Nat)
    (h46 : Accept closing46 P R)
    (h47 : Accept closing47 R (3::12::9::a4::A0))
    (hsmall : a4≤6) :
    ∃ j J, bounded J ∧ 10≤j ∧ j≤13 ∧
      R=11::5::9::j::J ∧
      exitCarry (j::J).reverse 0=1 ∧ exitCarry J 1=0 ∧
      a4=j%10+(j+exitCarry J.reverse 0)%10 ∧
      A0=aligned J 1 0 := by
  have hn := accepted_length closing47 R (3::12::9::a4::A0) (by decide) h47
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, R=a::b::c::F := by
    cases R with
    | nil => simp at hn
    | cons a R =>
      cases R with
      | nil => simp at hn
      | cons b R =>
        cases R with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have hc : c≤18 := h47.1 c (by simp)
  have bF : bounded F := fun x hx => h47.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hh : exitCarry (a::b::c::F).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => h47.1 x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::F).reverse 0=1 := by
    have hg := h47.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · rw [if_pos hz] at hg
      cases hg
    · omega
  have hhigh : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := eleven_twelve_prefix_three closing47 a b c 3 12 9 F (a4::A0) rfl h47
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[3,12,9] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨rfl,rfl,hcdata,hFone⟩ := eleven_twelve_five_phase47_3129_scalar
    a b c (exitCarry F.reverse 0) ha hb hc hk hhigh
    hp1.1 hp1.2.1 hp1.2.2.1
  have hcup : c≤11 := fourteen_phase46_prefix115_third_upper P F c h46
  have hc9 : c=9 := by omega
  obtain rfl := hc9
  obtain ⟨j,J,rfl⟩ : ∃ j J, F=j::J := by
    cases F with
    | nil => simp [exitCarry] at hFone
    | cons j J => exact ⟨j,J,rfl⟩
  have bj : j≤18 := bF j (by simp)
  have bJ : bounded J := fun x hx => bF x (by simp [hx])
  have hkr : exitCarry J.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bJ x (List.mem_reverse.mp hx))
  have hjk : (j+exitCarry J.reverse 0)/10=1 := by
    simpa only [high_cons] using hFone
  have hfull := eleven_twelve_five_phase47_complete_aligned
    (11::5::9::j::J) (3::12::9::a4::A0) h47
  have halign := hfull.1
  rw [aligned_cons,aligned_cons,aligned_cons] at halign
  have htail0 : aligned (j::J) 0 0=a4::A0 := by
    have hdrop := congrArg (List.drop 3) halign
    simpa using hdrop
  rw [aligned_cons] at htail0
  simp only [Nat.add_zero,List.cons.injEq] at htail0
  have heq : j%10+(j+exitCarry J.reverse 0)%10=a4 := htail0.1
  have dj := Nat.mod_add_div j 10
  have ej := Nat.mod_add_div (j+exitCarry J.reverse 0) 10
  rw [hjk] at ej
  have hjq : j/10=0 ∨ j/10=1 := by omega
  have hjbounds : 10≤j ∧ j≤13 := by
    rcases hjq with hjq|hjq
    all_goals rw [hjq] at dj
    all_goals omega
  have hjquot : j/10=1 := by omega
  have hJlow : exitCarry J 1=0 := by
    simpa [exitCarry,hjquot] using hfull.2
  have htail : A0=aligned J 1 0 := by
    simpa only [hjquot] using htail0.2.symm
  exact ⟨j,J,bJ,hjbounds.1,hjbounds.2,rfl,hFone,hJlow,heq.symm,htail⟩

/-- The original c5 route has an actual phase47 prefix11,5,9,j with
10≤j≤13. The complete suffix is retained, including its forward and
reverse carries and the full aligned phase48 tail. -/
theorem first228_phase59_prefix911_prefix11125_phase47_tail
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ a4 A0 j J, bounded A0 ∧ bounded J ∧ a4≤6 ∧
      10≤j ∧ j≤13 ∧
      Q ((76*k.val+199)%228)=11::5::9::j::J ∧
      Q ((76*k.val+200)%228)=3::12::9::a4::A0 ∧
      exitCarry (a4::A0).reverse 1=0 ∧
      exitCarry (j::J).reverse 0=1 ∧ exitCarry J 1=0 ∧
      a4=j%10+(j+exitCarry J.reverse 0)%10 ∧
      A0=aligned J 1 0 ∧
      Accept closing46 (Q ((76*k.val+198)%228)) (11::5::9::j::J) ∧
      Accept closing47 (11::5::9::j::J) (3::12::9::a4::A0) := by
  obtain ⟨a4,A0,bA0,hsmall,h48word,hAhigh⟩ :=
    first228_phase59_prefix911_prefix11125_earlier_head Q h k T R h59 h50
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr1 : (76*k.val+199)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have e46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have e47raw : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have htarget : Q (s+2)=3::12::9::a4::A0 := by
    simpa only [hr2] using h48word
  have e47 : Accept closing47 (Q (s+1)) (3::12::9::a4::A0) := by
    simpa only [htarget] using e47raw
  obtain ⟨j,J,bJ,hjlo,hjhi,hRword,hJhigh,hJlow,heq,htail⟩ :=
    phases46_47_prefix3129_small_fourth_sources (Q s) (Q (s+1)) A0 a4
      e46 e47 hsmall
  have h47word : Q ((76*k.val+199)%228)=11::5::9::j::J := by
    simpa only [hr1] using hRword
  have e46' : Accept closing46 (Q ((76*k.val+198)%228)) (11::5::9::j::J) := by
    change Accept closing46 (Q s) (11::5::9::j::J)
    simpa only [hRword] using e46
  have e47' : Accept closing47 (11::5::9::j::J) (3::12::9::a4::A0) := by
    simpa only [hRword] using e47
  exact ⟨a4,A0,j,J,bA0,bJ,hsmall,hjlo,hjhi,h47word,h48word,
    hAhigh,hJhigh,hJlow,heq,htail,e46',e47'⟩

#print axioms phases46_47_prefix3129_small_fourth_sources
#print axioms first228_phase59_prefix911_prefix11125_phase47_tail

/-! The c5 route retains the earlier actual phase44--46 words and full suffix. -/

private theorem eleven_twelve_five_early44_formula (A T : List Nat) (x y : Nat)
    (h44 : Accept closing44 A (8::x::y::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 1≤1 ∧
      (a+1)%10+(4+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10)=8 ∧
      (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10=x ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10=y := by
  have hn := accepted_length closing44 A (8::x::y::T) (by decide) h44
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h44.1 a (by simp)
  have hb : b≤18 := h44.1 b (by simp)
  have hc : c≤18 := h44.1 c (by simp)
  have bF : bounded F := fun z hz => h44.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hs : (c+exitCarry F.reverse 1)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 1)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing44 [a,b,c] F
  have hw := h44.2.2.1
  change frameWindow closing44 ([a,b,c]++F)=[]++(8::x::y::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing44 [a,b,c] (exitCarry F.reverse 1)=[8,x,y] := by
    simpa [closing44] using hp.symm
  have hp1 :
      [(a+1)%10+(4+(a+(b+(c+exitCarry F.reverse 1)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 1)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 1)/10)%10]=[8,x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem eleven_twelve_five_early45_formula (A T : List Nat) (x y : Nat)
    (hlen : 3≤A.length) (h45 : Accept closing45 A (x::y::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=16 ∧
      (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=x ∧
      (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10=y := by
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hlen
    | cons a A =>
      cases A with
      | nil => simp at hlen
      | cons b A =>
        cases A with
        | nil => simp at hlen
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h45.1 a (by simp)
  have hb : b≤18 := h45.1 b (by simp)
  have hc : c≤18 := h45.1 c (by simp)
  have bF : bounded F := fun z hz => h45.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hhi : exitCarry (a::b::c::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · exact hz
    · have hg := h45.2.1
      change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c] F
  have hw := h45.2.2.1
  change frameWindow closing45 ([a,b,c]++F)=[16]++(x::y::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c] (exitCarry F.reverse 0)=[16,x,y] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[16,x,y] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1⟩


private theorem eleven_twelve_five_early44_head_scalar
    (a b c k x y : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+(4+(a+(b+(c+k)/10)/10)/10)=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=x)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=y) :
    (a=3 ∨ a=12) ∧
      (x=2 → b=9 ∧ (c+k)/10=0) ∧
      (x=6 → b=3 ∨ b=12) := by
  have hq : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have aa : a=3 ∨ a=12 := by
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals rw [hl] at da
    all_goals omega
  refine ⟨aa,?_,?_⟩
  · intro hx
    rcases aa with rfl|rfl
    · have hsmall : 3+(b+(c+k)/10)/10<10 := by omega
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,
        Nat.mod_eq_of_lt hsmall] at h1
      omega
    · have hsmall : (12+(b+(c+k)/10)/10)%10=2+(b+(c+k)/10)/10 := by omega
      rw [hsmall] at h1
      simp only [Nat.reduceAdd,Nat.reduceDiv] at h1
      have rb : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have lb : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
      have db := Nat.mod_add_div (b+1) 10
      rcases rb with rb|rb <;> rcases lb with lb|lb
      all_goals rw [lb] at db
      all_goals omega
  · intro hx
    rcases aa with rfl|rfl
    · have hsmall : 3+(b+(c+k)/10)/10<10 := by omega
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,
        Nat.mod_eq_of_lt hsmall] at h1
      have rb : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have lb : b/10=0 ∨ b/10=1 := by omega
      have db := Nat.mod_add_div b 10
      rcases rb with rb|rb <;> rcases lb with lb|lb
      all_goals rw [lb] at db
      all_goals omega
    · have hsmall : (12+(b+(c+k)/10)/10)%10=2+(b+(c+k)/10)/10 := by omega
      rw [hsmall] at h1
      simp only [Nat.reduceAdd,Nat.reduceDiv] at h1
      have rb : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
      have lb : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
      have db := Nat.mod_add_div (b+1) 10
      rcases rb with rb|rb <;> rcases lb with lb|lb
      all_goals rw [lb] at db
      all_goals omega

private theorem eleven_twelve_five_early44_pair_bounds
    (P T : List Nat) (x y : Nat)
    (h44 : Accept closing44 P (8::x::y::T)) :
    (x=2 → 9≤y) ∧ (x=6 → y≤13) := by
  obtain ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,h0,h1,h2⟩ :=
    eleven_twelve_five_early44_formula P T x y h44
  obtain ⟨haCase,h2case,h6case⟩ := eleven_twelve_five_early44_head_scalar
    a b c (exitCarry F.reverse 1) x y ha hb hc hk h0 h1 h2
  have hq : (c+exitCarry F.reverse 1)/10≤1 := by omega
  refine ⟨?_,?_⟩
  · intro hx
    obtain ⟨rfl,hq0⟩ := h2case hx
    rw [hq0] at h2
    simp only [Nat.add_zero,Nat.reduceMod] at h2
    omega
  · intro hx
    have hbCase := h6case hx
    rcases haCase with rfl|rfl <;> rcases hbCase with rfl|rfl
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h2
    all_goals omega

private theorem eleven_twelve_five_early44_fourth_upper
    (P T : List Nat) (z : Nat)
    (h44 : Accept closing44 P (8::6::10::z::T)) : z≤17 := by
  have hn := accepted_length closing44 P (8::6::10::z::T) (by decide) h44
  obtain ⟨a,b,c,d,F,rfl⟩ : ∃ a b c d F, P=a::b::c::d::F := by
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c P =>
          cases P with
          | nil => simp at hn
          | cons d F => exact ⟨a,b,c,d,F,rfl⟩
  have ha : a≤18 := h44.1 a (by simp)
  have hb : b≤18 := h44.1 b (by simp)
  have hc : c≤18 := h44.1 c (by simp)
  have hd : d≤18 := h44.1 d (by simp)
  have bF : bounded F := fun x hx => h44.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hq : (d+exitCarry F.reverse 1)/10≤1 := by omega
  have hr : (c+(d+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have hs : (b+(c+(d+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have he : (a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=1 := by omega
  have hp := eleven_twelve_prefix_four closing44 a b c d 8 6 10 z F T rfl h44
  have hp1 :
      [(a+1)%10+(4+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10),
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry F.reverse 1)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry F.reverse 1)/10)%10]
        =[8,6,10,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,he] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨haCase,_,hbCase⟩ := eleven_twelve_five_early44_head_scalar
    a b c ((d+exitCarry F.reverse 1)/10) 6 10 ha hb hc hq
      hp1.1 hp1.2.1 hp1.2.2.1
  have hbCase := hbCase rfl
  have h2 := hp1.2.2.1
  have h3 := hp1.2.2.2.1
  rcases haCase with rfl|rfl <;> rcases hbCase with rfl|rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h2 h3
  all_goals
    have cq : c/10=0 ∨ c/10=1 := by omega
    have cp : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
    have dc := Nat.mod_add_div c 10
    have ec := Nat.mod_add_div (c+1) 10
    have cc : c=7 ∨ c=16 := by
      rcases cq with cq|cq <;> rcases cp with cp|cp
      all_goals rw [cq] at dc
      all_goals rw [cp] at ec
      all_goals omega
    rcases cc with rfl|rfl
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv] at h3
    all_goals omega


private theorem eleven_twelve_five_early46_scalar
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+k)/10)/10)/10=11)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=5)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=9) :
    (a=4 ∨ a=13) ∧ (b=1 ∨ b=10) ∧ (c=8 ∨ c=17) := by
  have hq : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have he : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have haCase : a=4 ∨ a=13 := by
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals rw [hl] at da
    all_goals omega
  have hbCase : b=1 ∨ b=10 := by
    have rb : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
    have lb : (b+(a+1)/10)/10=0 ∨ (b+(a+1)/10)/10=1 := by omega
    have db := Nat.mod_add_div (b+(a+1)/10) 10
    have ea := Nat.mod_add_div (a+(b+(c+k)/10)/10) 10
    rcases hl with hl|hl <;> rcases he with he|he <;>
      rcases rb with rb|rb <;> rcases lb with lb|lb
    all_goals rw [hl] at da
    all_goals rw [he] at ea
    all_goals rw [lb] at db
    all_goals omega
  have hcCase : c=8 ∨ c=17 := by
    rcases haCase with rfl|rfl <;> rcases hbCase with rfl|rfl
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h2
    all_goals
      have cq : c/10=0 ∨ c/10=1 := by omega
      have cp : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
      have ck : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
      have dc := Nat.mod_add_div c 10
      have ec := Nat.mod_add_div (c+1) 10
      have kc := Nat.mod_add_div (c+k) 10
      rcases cq with cq|cq <;> rcases cp with cp|cp <;> rcases ck with ck|ck
      all_goals rw [cq] at dc
      all_goals rw [cp] at ec
      all_goals rw [ck] at kc
      all_goals omega
  exact ⟨haCase,hbCase,hcCase⟩

private theorem eleven_twelve_five_early46_sources
    (P T : List Nat) (h46 : Accept closing46 P (11::5::9::T)) :
    ∃ a b c F, bounded F ∧ P=a::b::c::F ∧
      (a=4 ∨ a=13) ∧ (b=1 ∨ b=10) ∧ (c=8 ∨ c=17) := by
  have hn := accepted_length closing46 P (11::5::9::T) (by decide) h46
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, P=a::b::c::F := by
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b P =>
        cases P with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have bF : bounded F := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by omega
  have hp := eleven_twelve_prefix_three closing46 a b c 11 5 9 F T rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10]=[11,5,9] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,he,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨haCase,hbCase,hcCase⟩ := eleven_twelve_five_early46_scalar
    a b c (exitCarry F.reverse 0) ha hb hc hk hp1.1 hp1.2.1 hp1.2.2.1
  exact ⟨a,b,c,F,bF,rfl,haCase,hbCase,hcCase⟩

private theorem eleven_twelve_five_early45_scalar
    (a b c k x y : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hq : (a+(b+(c+k)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+k)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+k)/10)%10=x)
    (h2 : (c+(b+a/10)/10)%10+(c+k)%10=y)
    (hx : x=4 ∨ x=13) (hy : y=1 ∨ y=10) :
    a=8 ∧
      ((x=4 ∧ y=1 ∧ b=2 ∧ c=0 ∧ k=1) ∨
       (x=4 ∧ y=10 ∧ b=2 ∧ c=5 ∧ k=0) ∨
       (x=13 ∧ y=1 ∧ b=6 ∧ c=10 ∧ k=1) ∨
       (x=13 ∧ y=10 ∧ b=6 ∧ c=15 ∧ k=0)) := by
  have hcq : (c+k)/10≤1 := by omega
  have hbr : (b+(c+k)/10)/10≤1 := by omega
  have hasmall : a<10 := by omega
  have hatsmall : a+(b+(c+k)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hasmall,Nat.mod_eq_of_lt hatsmall] at h0
  have ha8 : a=8 ∧ (b+(c+k)/10)/10=0 := by omega
  obtain ⟨rfl,hbr0⟩ := ha8
  have hbsmall : b+(c+k)/10<10 := by omega
  have hbsmall0 : b<10 := by omega
  have hbdiv : b/10=0 := by omega
  simp only [Nat.reduceDiv,Nat.add_zero] at h1 h2
  rw [Nat.mod_eq_of_lt hbsmall0,Nat.mod_eq_of_lt hbsmall] at h1
  rw [hbdiv,Nat.add_zero] at h2
  have cd : c/10=0 ∨ c/10=1 := by omega
  have dc := Nat.mod_add_div c 10
  have kc := Nat.mod_add_div (c+k) 10
  refine ⟨rfl,?_⟩
  rcases hx with hx|hx
  · have hbc : b=2 ∧ (c+k)/10=0 := by omega
    obtain ⟨rfl,hck⟩ := hbc
    rw [hck] at kc
    rcases hy with hy|hy <;> rcases cd with cd|cd
    all_goals rw [cd] at dc
    all_goals omega
  · have hbc : b=6 ∧ (c+k)/10=1 := by omega
    obtain ⟨rfl,hck⟩ := hbc
    rw [hck] at kc
    rcases hy with hy|hy <;> rcases cd with cd|cd
    all_goals rw [cd] at dc
    all_goals omega

/-- The three actual earlier edges fix the predecessor of a phase47
prefix11,5,9. The remaining tail is retained as a complete aligned window,
including the terminal coefficient contributed by the actual low carry. -/
theorem phases44_to46_prefix1159_sources
    (A B C T : List Nat)
    (h44 : Accept closing44 A B)
    (h45 : Accept closing45 B C)
    (h46 : Accept closing46 C (11::5::9::T)) :
    ∃ D F, bounded D ∧ bounded F ∧
      B=8::6::10::13::D ∧ C=13::1::8::F ∧
      exitCarry D.reverse 0=1 ∧
      F=aligned D 1 0++[10+exitCarry D 1] := by
  obtain ⟨a,b,c,F,bF,rfl,haCase,hbCase,hcCase⟩ :=
    eleven_twelve_five_early46_sources C T h46
  have hn45 := accepted_length closing45 B (a::b::c::F) (by decide) h45
  have hlen45 : 3≤B.length := by simp only [List.length_cons] at hn45; omega
  obtain ⟨p,q,r,G,rfl,bG,hp,hq,hr,hk,hhi,h0,h1,h2⟩ :=
    eleven_twelve_five_early45_formula B (c::F) a b hlen45 h45
  obtain ⟨rfl,hcases⟩ := eleven_twelve_five_early45_scalar
    p q r (exitCarry G.reverse 0) a b hp hq hr hk hhi h0 h1 h2 haCase hbCase
  have hbounds := eleven_twelve_five_early44_pair_bounds A G q r h44
  rcases hcases with
    ⟨rfl,rfl,rfl,rfl,hG⟩|⟨rfl,rfl,rfl,rfl,hG⟩|
    ⟨rfl,rfl,rfl,rfl,hG⟩|⟨rfl,rfl,rfl,rfl,hG⟩
  · have hbad := hbounds.1 rfl
    omega
  · have hbad := hbounds.1 rfl
    omega
  · obtain ⟨d,D,rfl⟩ : ∃ d D, G=d::D := by
      cases G with
      | nil => simp [exitCarry] at hG
      | cons d D => exact ⟨d,D,rfl⟩
    have hd : d≤18 := bG d (by simp)
    have bD : bounded D := fun x hx => bG x (by simp [hx])
    have hkd : exitCarry D.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
    have hqd : (d+exitCarry D.reverse 0)/10=1 := by
      simpa only [high_cons] using hG
    have hprefix := take_window_prefix closing45 [8,6,10,d] D
    have hw := h45.2.2.1
    change frameWindow closing45 ([8,6,10,d]++D)=[16]++(13::1::c::F)++[] at hw
    rw [hw] at hprefix
    have hprefix0 : prefixFrame closing45 [8,6,10,d]
        (exitCarry D.reverse 0)=[16,13,1,c] := by
      simpa [closing45] using hprefix.symm
    have hdigit := congrArg (List.drop 3) hprefix0
    have heq : (d+1)%10+(d+exitCarry D.reverse 0)%10=c := by
      simpa [prefixFrame,closing45,digits,exitCarry] using hdigit
    have hdl : (d+1)/10=1 := by omega
    have dd := Nat.mod_add_div (d+1) 10
    have kd := Nat.mod_add_div (d+exitCarry D.reverse 0) 10
    rw [hdl] at dd
    rw [hqd] at kd
    have hlast : (c=8 ∧ d=13 ∧ exitCarry D.reverse 0=1) ∨
        (c=17 ∧ d=18 ∧ exitCarry D.reverse 0=0) := by omega
    rcases hlast with ⟨rfl,rfl,hD⟩|⟨rfl,rfl,hD⟩
    · have hlo : exitCarry D 1≤1 := exit_bound D 1 (by decide) bD
      have hloCase : exitCarry D 1=0 ∨ exitCarry D 1=1 := by omega
      have hwindow : window (8::6::10::13::D) 0 0
          [5+exitCarry D 1] [] [5]=[16]++(13::1::8::F)++[] := by
        rcases hloCase with hlo0|hlo1
        · simpa [frameWindow,closing45,exitCarry,hlo0] using h45.2.2.1
        · simpa [frameWindow,closing45,exitCarry,hlo1] using h45.2.2.1
      rw [odd_window] at hwindow
      simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hwindow
      have halign : aligned (8::6::10::13::D) 0 0=
          16::13::1::8::aligned D 1 0 := by
        rw [aligned_cons,aligned_cons,aligned_cons,aligned_cons]
        simp [high_cons,hD]
      rw [halign] at hwindow
      have htail : aligned D 1 0++[(5+exitCarry D 1)+5]=F := by
        simpa only [List.cons_append,List.nil_append,List.append_nil,
          List.cons.injEq,true_and] using hwindow
      have hsum : (5+exitCarry D 1)+5=10+exitCarry D 1 := by omega
      rw [hsum] at htail
      exact ⟨D,F,bD,bF,rfl,rfl,hD,htail.symm⟩
    · have hbad := eleven_twelve_five_early44_fourth_upper A D 18 h44
      omega
  · have hbad := hbounds.2 rfl
    omega

/-- On every original Fin3 lap, the c5 route retains actual words at
phases45--48 and all four preceding edges. The phase45 suffix has actual
reverse carry1 and exactly determines the complete phase46 suffix. -/
theorem first228_phase59_prefix911_prefix11125_phase45_tail
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ D F a4 A0 j J, bounded D ∧ bounded F ∧ bounded A0 ∧ bounded J ∧
      Q ((76*k.val+197)%228)=8::6::10::13::D ∧
      Q ((76*k.val+198)%228)=13::1::8::F ∧
      Q ((76*k.val+199)%228)=11::5::9::j::J ∧
      Q ((76*k.val+200)%228)=3::12::9::a4::A0 ∧
      exitCarry D.reverse 0=1 ∧
      F=aligned D 1 0++[10+exitCarry D 1] ∧
      a4≤6 ∧ 10≤j ∧ j≤13 ∧
      exitCarry (a4::A0).reverse 1=0 ∧
      exitCarry (j::J).reverse 0=1 ∧ exitCarry J 1=0 ∧
      a4=j%10+(j+exitCarry J.reverse 0)%10 ∧
      A0=aligned J 1 0 ∧
      Accept closing44 (Q ((76*k.val+196)%228)) (8::6::10::13::D) ∧
      Accept closing45 (8::6::10::13::D) (13::1::8::F) ∧
      Accept closing46 (13::1::8::F) (11::5::9::j::J) ∧
      Accept closing47 (11::5::9::j::J) (3::12::9::a4::A0) := by
  obtain ⟨a4,A0,j,J,bA0,bJ,hsmall,hjlo,hjhi,h47word,h48word,
      hAhigh,hJhigh,hJlow,heq,htail,e46,e47⟩ :=
    first228_phase59_prefix911_prefix11125_phase47_tail Q h k T R h59 h50
  let s : Nat := (76*k.val+196)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=44 := by dsimp [s]; omega
  have hm1 : (s+1)%76=45 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hr1 : (76*k.val+197)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+198)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have e44 : Accept closing44 (Q s) (Q (s+1)) := by
    simpa only [hm0,table44,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have e45 : Accept closing45 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table45,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have e46' : Accept closing46 (Q (s+2)) (11::5::9::j::J) := by
    simpa only [hr2] using e46
  obtain ⟨D,F,bD,bF,h45local,h46local,hDhigh,hFtail⟩ :=
    phases44_to46_prefix1159_sources (Q s) (Q (s+1)) (Q (s+2))
      (j::J) e44 e45 e46'
  have h45word : Q ((76*k.val+197)%228)=8::6::10::13::D := by
    simpa only [hr1] using h45local
  have h46word : Q ((76*k.val+198)%228)=13::1::8::F := by
    simpa only [hr2] using h46local
  have e44' : Accept closing44 (Q ((76*k.val+196)%228)) (8::6::10::13::D) := by
    change Accept closing44 (Q s) (8::6::10::13::D)
    simpa only [h45local] using e44
  have e45' : Accept closing45 (8::6::10::13::D) (13::1::8::F) := by
    simpa only [h45local,h46local] using e45
  have e46'' : Accept closing46 (13::1::8::F) (11::5::9::j::J) := by
    simpa only [h46local] using e46'
  exact ⟨D,F,a4,A0,j,J,bD,bF,bA0,bJ,h45word,h46word,h47word,h48word,
    hDhigh,hFtail,hsmall,hjlo,hjhi,hAhigh,hJhigh,hJlow,heq,htail,
    e44',e45',e46'',e47⟩

#print axioms phases44_to46_prefix1159_sources
#print axioms first228_phase59_prefix911_prefix11125_phase45_tail


/-- The actual closing46 terminal border is used on the complete word. -/
private theorem eleven_twelve_five_early46_right_end
    (P Z : List Nat) (a : Nat)
    (h46 : Accept closing46 (P++[a]) Z) : a=1 ∨ a=10 := by
  have ha : a≤18 := h46.1 a (by simp)
  have bP : bounded P := fun x hx => h46.1 x (List.mem_append_left [a] hx)
  have hb : exitCarry P 1≤1 := exit_bound P 1 (by decide) bP
  have hlo := exit_bound (P++[a]) 1 (by decide) h46.1
  have hhi := exit_bound (P++[a]).reverse 0 (by decide)
    (fun x hx => h46.1 x (List.mem_reverse.mp hx))
  have hl : exitCarry (P++[a]) 1=0 ∨ exitCarry (P++[a]) 1=1 := by omega
  have hh : exitCarry (P++[a]).reverse 0=0 ∨
      exitCarry (P++[a]).reverse 0=1 := by omega
  have hw : window (P++[a]) 1 0 [4+exitCarry (P++[a]) 1]
      [6+exitCarry (P++[a]).reverse 0] []=Z++[5] := by
    have hhr : exitCarry (a::P.reverse) 0=0 ∨
        exitCarry (a::P.reverse) 0=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append] using hh
    rcases hl with hl|hl <;> rcases hhr with hhr|hhr
    all_goals simpa [frameWindow,closing46,hl,hhr] using h46.2.2.1
  have hlast :
      (window (P++[a]) 1 0 [4+exitCarry (P++[a]) 1]
        [6+exitCarry (P++[a]).reverse 0] []).getLastD 0=
        4+exitCarry (P++[a]) 1+a%10 := by
    unfold window
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,List.append_nil]
    change (List.zipWith (·+·)
      (digits (P++[a]) 1++[4+exitCarry (P++[a]) 1])
      (([6+exitCarry (a::P.reverse) 0]++
        (digits P.reverse (a/10)).reverse)++[a%10])).getLastD 0=_
    rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
    simp
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  change (window (P++[a]) 1 0 [4+exitCarry (P++[a]) 1]
    [6+exitCarry (P++[a]).reverse 0] []).getLastD 0=
    (Z++[5]).getLastD 0 at he
  rw [hlast,List.getLastD_concat] at he
  have he' : (a+exitCarry P 1)/10+a%10=1 := by
    simp only [exit_append,exitCarry] at he
    omega
  have hc : (a+exitCarry P 1)/10=0 ∨ (a+exitCarry P 1)/10=1 := by omega
  rcases hc with hc0|hc1 <;> omega

/-- The complete right border forces the phase45 tail's forward carry0
and the terminal10 in the actual phase46 tail. All original words and
four actual earlier edges remain correlated. -/
theorem first228_phase59_prefix911_prefix11125_phase45_closed_tail
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ D a4 A0 j J, bounded D ∧ bounded (aligned D 1 0++[10]) ∧
      bounded A0 ∧ bounded J ∧
      Q ((76*k.val+197)%228)=8::6::10::13::D ∧
      Q ((76*k.val+198)%228)=13::1::8::(aligned D 1 0++[10]) ∧
      Q ((76*k.val+199)%228)=11::5::9::j::J ∧
      Q ((76*k.val+200)%228)=3::12::9::a4::A0 ∧
      exitCarry D.reverse 0=1 ∧ exitCarry D 1=0 ∧
      a4≤6 ∧ 10≤j ∧ j≤13 ∧
      exitCarry (a4::A0).reverse 1=0 ∧
      exitCarry (j::J).reverse 0=1 ∧ exitCarry J 1=0 ∧
      a4=j%10+(j+exitCarry J.reverse 0)%10 ∧
      A0=aligned J 1 0 ∧
      Accept closing44 (Q ((76*k.val+196)%228)) (8::6::10::13::D) ∧
      Accept closing45 (8::6::10::13::D) (13::1::8::(aligned D 1 0++[10])) ∧
      Accept closing46 (13::1::8::(aligned D 1 0++[10])) (11::5::9::j::J) ∧
      Accept closing47 (11::5::9::j::J) (3::12::9::a4::A0) := by
  obtain ⟨D,F,a4,A0,j,J,bD,bF,bA0,bJ,h45word,h46word,h47word,h48word,
      hDhigh,hFtail,hsmall,hjlo,hjhi,hAhigh,hJhigh,hJlow,heq,htail,
      e44,e45,e46,e47⟩ :=
    first228_phase59_prefix911_prefix11125_phase45_tail Q h k T R h59 h50
  have e46tail : Accept closing46
      ((13::1::8::aligned D 1 0)++[10+exitCarry D 1]) (11::5::9::j::J) := by
    simpa only [hFtail,List.cons_append] using e46
  have hlast := eleven_twelve_five_early46_right_end
    (13::1::8::aligned D 1 0) (11::5::9::j::J) (10+exitCarry D 1) e46tail
  have hDlow : exitCarry D 1=0 := by omega
  have hFclosed : F=aligned D 1 0++[10] := by
    simpa only [hDlow,Nat.add_zero] using hFtail
  refine ⟨D,a4,A0,j,J,bD,?_,bA0,bJ,h45word,?_,h47word,h48word,
    hDhigh,hDlow,hsmall,hjlo,hjhi,hAhigh,hJhigh,hJlow,heq,htail,e44,?_,?_,e47⟩
  · simpa only [hFclosed] using bF
  · simpa only [hFclosed] using h46word
  · simpa only [hFclosed] using e45
  · simpa only [hFclosed] using e46

#print axioms first228_phase59_prefix911_prefix11125_phase45_closed_tail


/-- Equal-width complete edges transfer a nonempty fourth-cell tail. -/
private theorem eleven_twelve_five_fourth_successor
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z : Nat) (A B : List Nat) (hg : Geometry f)
    (h : Accept f (a::b::c::d::A) (x::y::z::B)) :
    ∃ e E, B=e::E := by
  have hn := accepted_length f (a::b::c::d::A) (x::y::z::B) hg h
  cases B with
  | nil =>
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons e E => exact ⟨e,E,rfl⟩

/-- The actual phase54 tail carries restrict the phase53 fourth cell. -/
private theorem eleven_twelve_five_phase54_tail_first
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
  have hp := eleven_twelve_prefix_three closing54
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

private theorem eleven_twelve_five_fourth_scalar
    (a b c d e f kB kC kD kE : Nat)
    (ha : a≤6) (he : e≤18)
    (hkB : kB≤1) (hkC : kC≤1) (hkD : kD≤1) (hkE : kE≤1)
    (h48 : (a+1)%10+9=b)
    (h49 : b%10+(b+kB)%10=c)
    (h50 : c%10+5+(c+kC)/10=d)
    (hD : (d+kD)/10=0)
    (h51 : d%10+(d+kD)%10=e)
    (h52 : (e+1)%10+6+(e+kE)/10=f)
    (hf : f=9 ∨ f=10 ∨ f=14 ∨ f=15) :
    a=0 ∨ a=1 ∨ a=5 ∨ a=6 := by
  have hba : b=a+10 := by omega
  have hc : c=2*a+kB := by omega
  have hd : d<10 := by omega
  have hdk : d+kD<10 := by omega
  have hdmod : d%10=d := Nat.mod_eq_of_lt hd
  have hdkmod : (d+kD)%10=d+kD := Nat.mod_eq_of_lt hdk
  rw [hdmod,hdkmod] at h51
  have hcl : c/10=0 ∨ c/10=1 := by omega
  have hcr : (c+kC)/10=0 ∨ (c+kC)/10=1 := by omega
  have hel : (e+1)/10=0 ∨ (e+1)/10=1 := by omega
  have her : (e+kE)/10=0 ∨ (e+kE)/10=1 := by omega
  have dc := Nat.mod_add_div c 10
  have de := Nat.mod_add_div (e+1) 10
  rcases hcl with hcl|hcl <;> rcases hcr with hcr|hcr <;>
    rcases hel with hel|hel <;> rcases her with her|her
  all_goals rw [hcl] at dc
  all_goals rw [hcr] at h50
  all_goals rw [hel] at de
  all_goals rw [her] at h52
  all_goals omega

/-- The same actual five-edge chain and phase54 edge constrain the fourth
phase48 coefficient. The phase53-to54 aligned tail is retained explicitly. -/
private theorem eleven_twelve_five_fourth_full_chain
    (a b c d e f j : Nat) (A B C D E F J : List Nat)
    (ha : a≤6) (bF : bounded F)
    (hA : exitCarry (a::A).reverse 1=0)
    (hB : exitCarry (b::B).reverse 0=1)
    (hD : exitCarry (d::D).reverse 0=0)
    (hF : exitCarry (f::F).reverse 0=1)
    (hJ : exitCarry (j::J).reverse 0=0)
    (e48 : Accept closing48 (3::12::9::a::A) (5::6::2::b::B))
    (e49 : Accept closing49 (5::6::2::b::B) (11::12::5::c::C))
    (e50 : Accept closing50 (11::12::5::c::C) (3::5::8::d::D))
    (e51 : Accept closing51 (3::5::8::d::D) (6::10::16::e::E))
    (e52 : Accept closing52 (6::10::16::e::E) (9::7::8::f::F))
    (e54 : Accept closing54
      (14::17::(aligned (f::F) 0 0++[10])) (14::13::j::J)) :
    a=0 ∨ a=1 ∨ a=5 ∨ a=6 := by
  have ba : a≤18 := e48.1 a (by simp)
  have bb : b≤18 := e49.1 b (by simp)
  have bc : c≤18 := e50.1 c (by simp)
  have bd : d≤18 := e51.1 d (by simp)
  have be : e≤18 := e52.1 e (by simp)
  have bA : bounded A := fun x hx => e48.1 x (by simp [hx])
  have bB : bounded B := fun x hx => e49.1 x (by simp [hx])
  have bC : bounded C := fun x hx => e50.1 x (by simp [hx])
  have bD : bounded D := fun x hx => e51.1 x (by simp [hx])
  have bE : bounded E := fun x hx => e52.1 x (by simp [hx])
  have kA : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have kB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have kC : exitCarry C.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bC x (List.mem_reverse.mp hx))
  have kD : exitCarry D.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
  have kE : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have qA : (a+exitCarry A.reverse 1)/10=0 := by
    simpa only [high_cons] using hA
  have qB : (b+exitCarry B.reverse 0)/10=1 := by
    simpa only [high_cons] using hB
  have qD : (d+exitCarry D.reverse 0)/10=0 := by
    simpa only [high_cons] using hD
  have qC : (c+exitCarry C.reverse 1)/10=0 ∨
      (c+exitCarry C.reverse 1)/10=1 := by omega
  have qE : (e+exitCarry E.reverse 0)/10=0 ∨
      (e+exitCarry E.reverse 0)/10=1 := by omega
  have hp48 := eleven_twelve_prefix_four closing48
    3 12 9 a 5 6 2 b A B rfl e48
  have hd48 := congrArg (List.drop 3) hp48
  have he48 : (a+1)%10+9=b := by
    simpa [prefixFrame,closing48,digits,exitCarry,qA] using hd48
  have hp49 := eleven_twelve_prefix_four closing49
    5 6 2 b 11 12 5 c B C rfl e49
  have hd49 := congrArg (List.drop 3) hp49
  have he49 : b%10+(b+exitCarry B.reverse 0)%10=c := by
    simpa [prefixFrame,closing49,f5,digits,exitCarry,qB] using hd49
  have hp50 := eleven_twelve_prefix_four closing50
    11 12 5 c 3 5 8 d C D rfl e50
  have hd50 := congrArg (List.drop 3) hp50
  have he50 : c%10+5+(c+exitCarry C.reverse 1)/10=d := by
    rcases qC with qC|qC
    all_goals
      simpa [prefixFrame,closing50,digits,exitCarry,qC,Nat.add_assoc] using hd50
  have hp51 := eleven_twelve_prefix_four closing51
    3 5 8 d 6 10 16 e D E rfl e51
  have hd51 := congrArg (List.drop 3) hp51
  have he51 : d%10+(d+exitCarry D.reverse 0)%10=e := by
    simpa [prefixFrame,closing51,digits,exitCarry,qD] using hd51
  have hp52 := eleven_twelve_prefix_four closing52
    6 10 16 e 9 7 8 f E F rfl e52
  have hd52 := congrArg (List.drop 3) hp52
  have he52 : (e+1)%10+6+(e+exitCarry E.reverse 0)/10=f := by
    rcases qE with qE|qE
    all_goals
      simpa [prefixFrame,closing52,digits,exitCarry,qE,Nat.add_assoc] using hd52
  have hf : f≤16 := by
    have hm : (e+1)%10<10 := Nat.mod_lt _ (by decide)
    have hq : (e+exitCarry E.reverse 0)/10≤1 := by omega
    omega
  have hfcases := eleven_twelve_five_phase54_tail_first f j F J
    hf bF hF hJ e54
  exact eleven_twelve_five_fourth_scalar a b c d e f
    (exitCarry B.reverse 0) (exitCarry C.reverse 1)
    (exitCarry D.reverse 0) (exitCarry E.reverse 0)
    ha be kB kC kD kE he48 he49 he50 qD he51 he52 hfcases

/-- The actual phase59 route and phase50 third cell5 restrict the displayed
phase48 fourth cell. All intermediate words belong to the same original lap. -/
theorem first228_phase59_prefix911_prefix11125_fourth_cases
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat) (a4 : Nat) (A0 : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R)
    (h48fixed : Q ((76*k.val+200)%228)=3::12::9::a4::A0) :
    a4=0 ∨ a4=1 ∨ a4=5 ∨ a4=6 := by
  obtain ⟨D45,a4',A0',j47,J47,bD45,bF46,bA0',bJ47,
      h45word,h46word,h47word,h48word,hD45hi,hD45lo,
      hsmall,hjlo,hjhi,hAhigh,hJ47hi,hJ47lo,heq,htail,
      e44old,e45old,e46old,e47old⟩ :=
    first228_phase59_prefix911_prefix11125_phase45_closed_tail Q h k T R h59 h50
  have h48tail := congrArg (List.drop 3) (h48word.symm.trans h48fixed)
  change a4'::A0'=a4::A0 at h48tail
  have ha4eq : a4'=a4 := (List.cons.inj h48tail).1
  have hA0eq : A0'=A0 := (List.cons.inj h48tail).2
  have hsmallfixed : a4≤6 := by simpa only [ha4eq] using hsmall
  have hAhighfixed : exitCarry (a4::A0).reverse 1=0 := by
    simpa only [ha4eq,hA0eq] using hAhigh
  obtain ⟨a,b,v,w,c,g,u,z,A,B,C,D,E,F,bA,bB,bC,bD,bE,bF,
      h48,h49,h50third,h51,h52,h53,hR,hab,hBwhole,hDwhole,hFlow,
      hFhigh,e48,e49,e50,e51,e52,hwlo,hc,hclo,hcases⟩ :=
    first228_phase59_prefix911_prefix1112_third_cases Q h k T (5::R) h59 h50
  have hc5 : c=5 := (List.cons.inj hR.symm).1
  rcases hc5 with rfl
  have h48eq : a=3 ∧ b=12 ∧ v=9 ∧ A=a4::A0 := by
    simpa only [List.cons.injEq] using h48.symm.trans h48fixed
  rcases h48eq with ⟨rfl,rfl,rfl,rfl⟩
  have hkB : exitCarry B.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
  have hwB : w=2 ∧ exitCarry B.reverse 0=1 := by omega
  rcases hwB with ⟨rfl,hBhigh⟩
  have hguz : g=8 ∧ u=16 ∧ z=8 ∧ exitCarry D.reverse 0=0 := by omega
  rcases hguz with ⟨rfl,rfl,rfl,hDhigh⟩
  have hFcarry : exitCarry F.reverse 0=1 := by omega
  obtain ⟨b4,B0,rfl⟩ := eleven_twelve_five_fourth_successor
    closing48 3 12 9 a4 5 6 2 A0 B (by decide) e48
  obtain ⟨c4,C0,rfl⟩ := eleven_twelve_five_fourth_successor
    closing49 5 6 2 b4 11 12 5 B0 C (by decide) e49
  obtain ⟨d4,D0,rfl⟩ := eleven_twelve_five_fourth_successor
    closing50 11 12 5 c4 3 5 8 C0 D (by decide) e50
  obtain ⟨e4,E0,rfl⟩ := eleven_twelve_five_fourth_successor
    closing51 3 5 8 d4 6 10 16 D0 E (by decide) e51
  obtain ⟨f4,F0,rfl⟩ := eleven_twelve_five_fourth_successor
    closing52 6 10 16 e4 9 7 8 E0 F (by decide) e52
  obtain ⟨u55,v54,g53,J54,H53,bJ54,bH53,h55,h54,h53other,
      h54cases,h54rest⟩ :=
    first228_phase59_prefix911_phase53_sources Q h k T h59
  have h53tail := congrArg (List.drop 2) (h53other.symm.trans h53)
  change g53::H53=8::f4::F0 at h53tail
  rcases List.cons.inj h53tail with ⟨rfl,rfl⟩
  have h54pair : u55=13 ∧ v54=17 := by omega
  rcases h54pair with ⟨rfl,rfl⟩
  have hJne : J54≠[] := h54rest.2.2.2.1
  cases J54 with
  | nil => exact (hJne rfl).elim
  | cons j54 J0 =>
    let s : Nat := (76*k.val+206)%228
    have hk : k.val<3 := k.isLt
    have hs : s<228 := Nat.mod_lt _ (by decide)
    have hs1 : s+1<228 := by dsimp [s]; omega
    have hm : s%76=54 := by dsimp [s]; omega
    have hr : (76*k.val+207)%228=s+1 := by dsimp [s]; omega
    have hl := (literal_first228_iff_original Q).mpr h
    have hedge : Accept closing54 (Q s) (Q (s+1)) := by
      simpa only [hm,table54,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
        using hl s hs
    have hsource : Q s=14::17::(aligned (f4::F0) 0 0++[10]) := by
      simpa only [s] using h54
    have htarget : Q (s+1)=14::13::j54::J0 := by
      simpa only [hr] using h55
    have e54 : Accept closing54
        (14::17::(aligned (f4::F0) 0 0++[10])) (14::13::j54::J0) := by
      simpa only [hsource,htarget] using hedge
    have bF0 : bounded F0 := fun x hx => bF x (by simp [hx])
    exact eleven_twelve_five_fourth_full_chain a4 b4 c4 d4 e4 f4 j54
      A0 B0 C0 D0 E0 F0 J0 hsmallfixed bF0 hAhighfixed hBhigh hDhigh hFcarry
      h54rest.2.1 e48 e49 e50 e51 e52 e54

/-- The earlier closed-tail contract retains all four original edges and
now records the correlated fourth-cell/carry alternatives. These are necessary
cases, not realizability claims and not an exclusion of the remaining route. -/
theorem first228_phase59_prefix911_prefix11125_closed_tail_fourth_cases
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ D a4 A0 j J, bounded D ∧ bounded (aligned D 1 0++[10]) ∧
      bounded A0 ∧ bounded J ∧
      Q ((76*k.val+197)%228)=8::6::10::13::D ∧
      Q ((76*k.val+198)%228)=13::1::8::(aligned D 1 0++[10]) ∧
      Q ((76*k.val+199)%228)=11::5::9::j::J ∧
      Q ((76*k.val+200)%228)=3::12::9::a4::A0 ∧
      exitCarry D.reverse 0=1 ∧ exitCarry D 1=0 ∧
      a4≤6 ∧ 10≤j ∧ j≤13 ∧
      exitCarry (a4::A0).reverse 1=0 ∧
      exitCarry (j::J).reverse 0=1 ∧ exitCarry J 1=0 ∧
      a4=j%10+(j+exitCarry J.reverse 0)%10 ∧
      A0=aligned J 1 0 ∧
      Accept closing44 (Q ((76*k.val+196)%228)) (8::6::10::13::D) ∧
      Accept closing45 (8::6::10::13::D) (13::1::8::(aligned D 1 0++[10])) ∧
      Accept closing46 (13::1::8::(aligned D 1 0++[10])) (11::5::9::j::J) ∧
      Accept closing47 (11::5::9::j::J) (3::12::9::a4::A0) ∧
      ((a4=0 ∧ j=10 ∧ exitCarry J.reverse 0=0) ∨
       (a4=1 ∧ j=10 ∧ exitCarry J.reverse 0=1) ∨
       (a4=5 ∧ j=12 ∧ exitCarry J.reverse 0=1) ∨
       (a4=6 ∧ j=13 ∧ exitCarry J.reverse 0=0)) := by
  obtain ⟨D,a4,A0,j,J,bD,bF,bA0,bJ,h45word,h46word,h47word,h48word,
      hDhigh,hDlow,hsmall,hjlo,hjhi,hAhigh,hJhigh,hJlow,heq,htail,
      e44,e45,e46,e47⟩ :=
    first228_phase59_prefix911_prefix11125_phase45_closed_tail Q h k T R h59 h50
  have ha4 := first228_phase59_prefix911_prefix11125_fourth_cases
    Q h k T R a4 A0 h59 h50 h48word
  have hkJ : exitCarry J.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bJ x (List.mem_reverse.mp hx))
  have hjdiv : j/10=1 := by omega
  have hjkdiv : (j+exitCarry J.reverse 0)/10=1 := by omega
  have dj := Nat.mod_add_div j 10
  have djk := Nat.mod_add_div (j+exitCarry J.reverse 0) 10
  rw [hjdiv] at dj
  rw [hjkdiv] at djk
  have hcases :
      (a4=0 ∧ j=10 ∧ exitCarry J.reverse 0=0) ∨
      (a4=1 ∧ j=10 ∧ exitCarry J.reverse 0=1) ∨
      (a4=5 ∧ j=12 ∧ exitCarry J.reverse 0=1) ∨
      (a4=6 ∧ j=13 ∧ exitCarry J.reverse 0=0) := by omega
  exact ⟨D,a4,A0,j,J,bD,bF,bA0,bJ,h45word,h46word,h47word,h48word,
    hDhigh,hDlow,hsmall,hjlo,hjhi,hAhigh,hJhigh,hJlow,heq,htail,
    e44,e45,e46,e47,hcases⟩

#print axioms first228_phase59_prefix911_prefix11125_fourth_cases
#print axioms first228_phase59_prefix911_prefix11125_closed_tail_fourth_cases


/-- The exact fourth column of the phase46 edge keeps the phase45
fifth-cell alternatives correlated with the phase47 fourth coefficient. -/
private theorem eleven_twelve_five_fifth_scalar
    (d x j k r : Nat) (hd : d≤18) (hx : x≤18)
    (hk : k≤1) (hr : r≤1)
    (hD : (d+k)/10=1)
    (hX : (d+1)%10+(d+k)%10=x)
    (hJ : x%10+8+(x+r)/10=j)
    (hj : j=10 ∨ j=12 ∨ j=13) :
    (j=10 ∧ ((d=10 ∧ k=1) ∨ (d=15 ∧ k=0))) ∨
    (j=12 ∧ ((d=11 ∧ k=1) ∨ (d=16 ∧ k=0))) ∨
    (j=13 ∧ ((d=12 ∧ k=0) ∨ (d=16 ∧ k=1))) := by
  have qd : (d+1)/10=0 ∨ (d+1)/10=1 := by omega
  have qx : x/10=0 ∨ x/10=1 := by omega
  have qxr : (x+r)/10=0 ∨ (x+r)/10=1 := by omega
  have dd := Nat.mod_add_div (d+1) 10
  have dk := Nat.mod_add_div (d+k) 10
  have dx := Nat.mod_add_div x 10
  rw [hD] at dk
  rcases qd with qd|qd <;> rcases qx with qx|qx <;>
    rcases qxr with qxr|qxr
  all_goals rw [qd] at dd
  all_goals rw [qx] at dx
  all_goals rw [qxr] at hJ
  all_goals omega

/-- A complete earlier edge identifies the fifth coefficient and retains
the remaining finite tail's actual forward exit. -/
private theorem eleven_twelve_five_phase45_fifth_inverse
    (d j : Nat) (E J : List Nat)
    (hd : d≤18) (bE : bounded E)
    (hDhigh : exitCarry (d::E).reverse 0=1)
    (hDlow : exitCarry (d::E) 1=0)
    (hj : j=10 ∨ j=12 ∨ j=13)
    (h46 : Accept closing46
      (13::1::8::(aligned (d::E) 1 0++[10])) (11::5::9::j::J)) :
    exitCarry E 1=0 ∧
    ((j=10 ∧ ((d=10 ∧ exitCarry E.reverse 0=1) ∨
              (d=15 ∧ exitCarry E.reverse 0=0))) ∨
     (j=12 ∧ ((d=11 ∧ exitCarry E.reverse 0=1) ∨
              (d=16 ∧ exitCarry E.reverse 0=0))) ∨
     (j=13 ∧ ((d=12 ∧ exitCarry E.reverse 0=0) ∨
              (d=16 ∧ exitCarry E.reverse 0=1)))) := by
  have hkE : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun y hy => bE y (List.mem_reverse.mp hy))
  have hqD : (d+exitCarry E.reverse 0)/10=1 := by
    simpa only [high_cons] using hDhigh
  let x : Nat := (d+1)%10+(d+exitCarry E.reverse 0)%10
  let K : List Nat := aligned E ((d+1)/10) 0++[10]
  have hF : aligned (d::E) 1 0++[10]=x::K := by
    simp [x,K,aligned_cons]
  have h46' : Accept closing46 (13::1::8::x::K) (11::5::9::j::J) := by
    simpa only [hF] using h46
  have hx : x≤18 := h46'.1 x (by simp)
  have bK : bounded K := fun y hy => h46'.1 y (by simp [hy])
  have hkK : exitCarry K.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun y hy => bK y (List.mem_reverse.mp hy))
  have hqK : (x+exitCarry K.reverse 0)/10=0 ∨
      (x+exitCarry K.reverse 0)/10=1 := by omega
  have hp := eleven_twelve_prefix_four closing46
    13 1 8 x 11 5 9 j K J rfl h46'
  have ht := congrArg (List.drop 3) hp
  have heq : x%10+8+(x+exitCarry K.reverse 0)/10=j := by
    rcases hqK with hqK|hqK
    all_goals
      simpa [prefixFrame,closing46,digits,exitCarry,hqK,Nat.add_assoc] using ht
  have hcases := eleven_twelve_five_fifth_scalar d x j
    (exitCarry E.reverse 0) (exitCarry K.reverse 0)
    hd hx hkE hkK hqD rfl heq hj
  have hdlo : 10≤d := by omega
  have hdlow : (d+1)/10=1 := by omega
  have hElow : exitCarry E 1=0 := by
    simpa only [exitCarry,hdlow] using hDlow
  exact ⟨hElow,hcases⟩


/-- The same original c5 route retains the complete four-edge closed-tail
contract and correlates the phase45 fifth coefficient with the phase47
fourth coefficient. No alternative is asserted realizable. -/
theorem first228_phase59_prefix911_prefix11125_phase45_fifth_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ d E a4 A0 j J, bounded (d::E) ∧
      bounded (aligned (d::E) 1 0++[10]) ∧ bounded A0 ∧ bounded J ∧
      Q ((76*k.val+197)%228)=8::6::10::13::d::E ∧
      Q ((76*k.val+198)%228)=13::1::8::(aligned (d::E) 1 0++[10]) ∧
      Q ((76*k.val+199)%228)=11::5::9::j::J ∧
      Q ((76*k.val+200)%228)=3::12::9::a4::A0 ∧
      exitCarry (d::E).reverse 0=1 ∧ exitCarry (d::E) 1=0 ∧
      exitCarry E 1=0 ∧
      a4≤6 ∧ 10≤j ∧ j≤13 ∧
      exitCarry (a4::A0).reverse 1=0 ∧
      exitCarry (j::J).reverse 0=1 ∧ exitCarry J 1=0 ∧
      a4=j%10+(j+exitCarry J.reverse 0)%10 ∧
      A0=aligned J 1 0 ∧
      Accept closing44 (Q ((76*k.val+196)%228)) (8::6::10::13::d::E) ∧
      Accept closing45 (8::6::10::13::d::E)
        (13::1::8::(aligned (d::E) 1 0++[10])) ∧
      Accept closing46 (13::1::8::(aligned (d::E) 1 0++[10])) (11::5::9::j::J) ∧
      Accept closing47 (11::5::9::j::J) (3::12::9::a4::A0) ∧
      ((a4=0 ∧ j=10 ∧ exitCarry J.reverse 0=0) ∨
       (a4=1 ∧ j=10 ∧ exitCarry J.reverse 0=1) ∨
       (a4=5 ∧ j=12 ∧ exitCarry J.reverse 0=1) ∨
       (a4=6 ∧ j=13 ∧ exitCarry J.reverse 0=0)) ∧
      ((j=10 ∧ ((d=10 ∧ exitCarry E.reverse 0=1) ∨
                (d=15 ∧ exitCarry E.reverse 0=0))) ∨
       (j=12 ∧ ((d=11 ∧ exitCarry E.reverse 0=1) ∨
                (d=16 ∧ exitCarry E.reverse 0=0))) ∨
       (j=13 ∧ ((d=12 ∧ exitCarry E.reverse 0=0) ∨
                (d=16 ∧ exitCarry E.reverse 0=1)))) := by
  obtain ⟨D,a4,A0,j,J,bD,bF,bA0,bJ,h45word,h46word,h47word,h48word,
      hDhigh,hDlow,hsmall,hjlo,hjhi,hAhigh,hJhigh,hJlow,heq,htail,
      e44,e45,e46,e47,hfour⟩ :=
    first228_phase59_prefix911_prefix11125_closed_tail_fourth_cases
      Q h k T R h59 h50
  cases D with
  | nil => simp [exitCarry] at hDhigh
  | cons d E =>
    have hd : d≤18 := bD d (by simp)
    have bE : bounded E := fun y hy => bD y (by simp [hy])
    have hj : j=10 ∨ j=12 ∨ j=13 := by omega
    obtain ⟨hElow,hfifth⟩ := eleven_twelve_five_phase45_fifth_inverse
      d j E J hd bE hDhigh hDlow hj e46
    exact ⟨d,E,a4,A0,j,J,bD,bF,bA0,bJ,h45word,h46word,h47word,h48word,
      hDhigh,hDlow,hElow,hsmall,hjlo,hjhi,hAhigh,hJhigh,hJlow,heq,htail,
      e44,e45,e46,e47,hfour,hfifth⟩

#print axioms first228_phase59_prefix911_prefix11125_phase45_fifth_sources

private theorem eleven_twelve_five_earlier42_formula (A T : List Nat) (x y z : Nat)
    (h42 : Accept closing42 A (x::y::z::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      a%10+(5+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10)=x ∧
      (b+a/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=y ∧
      (c+(b+a/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=z := by
  have hn := accepted_length closing42 A (x::y::z::T) (by decide) h42
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h42.1 a (by simp)
  have hb : b≤18 := h42.1 b (by simp)
  have hc : c≤18 := h42.1 c (by simp)
  have bF : bounded F := fun z hz => h42.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hs : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hr : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have he : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∨
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by omega
  have hp := take_window_prefix closing42 [a,b,c] F
  have hw := h42.2.2.1
  change frameWindow closing42 ([a,b,c]++F)=[]++(x::y::z::T)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing42 [a,b,c] (exitCarry F.reverse 0)=[x,y,z] := by
    simpa [closing42] using hp.symm
  have hp1 :
      [a%10+(5+(a+(b+(c+exitCarry F.reverse 0)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10]=[x,y,z] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing42,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem eleven_twelve_five_earlier43_formula (A T : List Nat) (x y z : Nat)
    (h43 : Accept closing43 A (x::y::z::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=x ∧
      (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=y ∧
      (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10=z := by
  have hn := accepted_length closing43 A (x::y::z::T) (by decide) h43
  obtain ⟨a,b,c,F,rfl⟩ : ∃ a b c F, A=a::b::c::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b A =>
        cases A with
        | nil => simp at hn
        | cons c F => exact ⟨a,b,c,F,rfl⟩
  have ha : a≤18 := h43.1 a (by simp)
  have hb : b≤18 := h43.1 b (by simp)
  have hc : c≤18 := h43.1 c (by simp)
  have bF : bounded F := fun z hz => h43.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hhi : exitCarry (a::b::c::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::F).reverse 0=0
    · exact hz
    · have hg := h43.2.1
      change (if exitCarry (a::b::c::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing43 [a,b,c] F
  have hw := h43.2.2.1
  change frameWindow closing43 ([a,b,c]++F)=[]++(x::y::z::T)++[10] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing43 [a,b,c] (exitCarry F.reverse 0)=[x,y,z] := by
    simpa [closing43] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+a/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+a/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[x,y,z] := by
    simpa [prefixFrame,closing43,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1⟩


/-- Two specific complete phase42 prefixes impose opposite third-cell
bounds. The quotient branches are explicit. -/
private theorem eleven_twelve_five_earlier42_six_bounds_scalar
    (a b c k y z : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : a%10+(5+(a+(b+(c+k)/10)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+(c+k)/10)/10)%10=y)
    (h2 : (c+(b+a/10)/10)%10+(b+(c+k)/10)%10=z) :
    (y=1 → z≤10) ∧ (y=6 → 4≤z) := by
  have hs : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hac : a=1 ∨ a=10 := by
    have hl : a/10=0 ∨ a/10=1 := by omega
    have he : (a+(b+(c+k)/10)/10)/10=0 ∨
        (a+(b+(c+k)/10)/10)/10=1 := by omega
    have hd := Nat.mod_add_div a 10
    rcases hl with hl|hl <;> rcases he with he|he
    all_goals
      rw [hl] at hd
      rw [he] at h0
      omega
  have qC : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have qB : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have qL : (b+a/10)/10=0 ∨ (b+a/10)/10=1 := by omega
  have qT : (c+(b+a/10)/10)/10=0 ∨
      (c+(b+a/10)/10)/10=1 := by omega
  have dbL := Nat.mod_add_div (b+a/10) 10
  have dbH := Nat.mod_add_div (b+(c+k)/10) 10
  have dcL := Nat.mod_add_div (c+(b+a/10)/10) 10
  have dcH := Nat.mod_add_div (c+k) 10
  have mbL := Nat.mod_lt (b+a/10) (by decide : 0<10)
  have mbH := Nat.mod_lt (b+(c+k)/10) (by decide : 0<10)
  have mcL := Nat.mod_lt (c+(b+a/10)/10) (by decide : 0<10)
  have mcH := Nat.mod_lt (c+k) (by decide : 0<10)
  rcases hac with rfl|rfl
  all_goals
    rcases qC with qC|qC <;> rcases qB with qB|qB <;>
      rcases qL with qL|qL <;> rcases qT with qT|qT
  all_goals
    simp only [qC,qB,qL,qT,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] at h1 h2 dbL dbH dcL dcH mbL mbH mcL mcH
  all_goals omega

/-- The phase44 source coefficients are extracted from the same complete
window that gives the phase45 prefix8,6,10. -/
private theorem eleven_twelve_five_earlier44_8610_sources
    (P T : List Nat) (h44 : Accept closing44 P (8::6::10::T)) :
    ∃ a b c G, P=a::b::c::G ∧ bounded G ∧
      (a=3 ∨ a=12) ∧ (b=3 ∨ b=12) ∧ (c=7 ∨ c=16) := by
  obtain ⟨a,b,c,G,rfl,bG,ha,hb,hc,hk,h0,h1,h2⟩ :=
    eleven_twelve_five_early44_formula P T 6 10 h44
  obtain ⟨haCase,_,hbCase⟩ := eleven_twelve_five_early44_head_scalar
    a b c (exitCarry G.reverse 1) 6 10 ha hb hc hk h0 h1 h2
  have hbCase := hbCase rfl
  have hq : (c+exitCarry G.reverse 1)/10≤1 := by omega
  have hcCase : c=7 ∨ c=16 := by
    rcases haCase with rfl|rfl <;> rcases hbCase with rfl|rfl
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h2
    all_goals
      have cq : c/10=0 ∨ c/10=1 := by omega
      have cp : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
      have dc := Nat.mod_add_div c 10
      have ec := Nat.mod_add_div (c+1) 10
      rcases cq with cq|cq <;> rcases cp with cp|cp
      all_goals rw [cq] at dc
      all_goals rw [cp] at ec
      all_goals omega
  exact ⟨a,b,c,G,rfl,bG,haCase,hbCase,hcCase⟩


/-- Three consecutive complete earlier edges fix the actual phase43 and
phase44 prefixes feeding phase45 prefix8,6,10. The whole aligned tail and
both phase43 tail exits are retained. -/
theorem phases42_43_44_prefix8610_sources
    (A B C T : List Nat)
    (h42 : Accept closing42 A B) (h43 : Accept closing43 B C)
    (h44 : Accept closing44 C (8::6::10::T)) :
    ∃ F G, bounded F ∧ bounded G ∧
      B=6::6::8::F ∧ C=12::12::16::G ∧
      exitCarry F.reverse 0=0 ∧ exitCarry F 0=0 ∧
      G=aligned F 0 0 := by
  obtain ⟨a,b,c,G,rfl,bG,haCase,hbCase,hcCase⟩ :=
    eleven_twelve_five_earlier44_8610_sources C T h44
  obtain ⟨d,e,f,F,rfl,bF,hd,he,hf,hk,hguard,h0,h1,h2⟩ :=
    eleven_twelve_five_earlier43_formula B G a b c h43
  obtain ⟨a42,b42,c42,K,hA,bK,ha42,hb42,hc42,hk42,h42zero,h42one,h42two⟩ :=
    eleven_twelve_five_earlier42_formula A F d e f h42
  have hd5 : 5≤d := by omega
  have qF : (f+exitCarry F.reverse 0)/10≤1 := by omega
  have qE : (e+(f+exitCarry F.reverse 0)/10)/10≤1 := by omega
  have hdsmall : d<10 := by omega
  have hdsum : d+(e+(f+exitCarry F.reverse 0)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hdsmall,Nat.mod_eq_of_lt hdsum] at h0
  have hdcase : d=6 ∧ a=12 ∧ (e+(f+exitCarry F.reverse 0)/10)/10=0 := by omega
  rcases hdcase with ⟨rfl,rfl,hqE⟩
  have h42bounds := eleven_twelve_five_earlier42_six_bounds_scalar
    a42 b42 c42 (exitCarry K.reverse 0) e f
    ha42 hb42 hc42 hk42 h42zero h42one h42two
  have hesum : e+(f+exitCarry F.reverse 0)/10<10 := by omega
  have hesmall : e<10 := by omega
  simp only [Nat.reduceDiv,Nat.add_zero] at h1
  rw [Nat.mod_eq_of_lt hesmall,Nat.mod_eq_of_lt hesum] at h1
  have hecase :
      (e=1 ∧ b=3 ∧ (f+exitCarry F.reverse 0)/10=1) ∨
      (e=6 ∧ b=12 ∧ (f+exitCarry F.reverse 0)/10=0) := by omega
  rcases hecase with ⟨rfl,rfl,hqF⟩|⟨rfl,rfl,hqF⟩
  · have hf10 : f≤10 := h42bounds.1 rfl
    simp only [Nat.reduceDiv,Nat.add_zero] at h2
    have qf : f/10=0 ∨ f/10=1 := by omega
    have df := Nat.mod_add_div f 10
    have dfk := Nat.mod_add_div (f+exitCarry F.reverse 0) 10
    have mf := Nat.mod_lt f (by decide : 0<10)
    have mfk := Nat.mod_lt (f+exitCarry F.reverse 0) (by decide : 0<10)
    rw [hqF] at dfk
    rcases qf with qf|qf
    all_goals rw [qf] at df
    all_goals omega
  · have hf4 : 4≤f := h42bounds.2 rfl
    have hfsum : f+exitCarry F.reverse 0<10 := by omega
    have hfsmall : f<10 := by omega
    simp only [Nat.reduceDiv,Nat.add_zero] at h2
    rw [Nat.mod_eq_of_lt hfsmall,Nat.mod_eq_of_lt hfsum] at h2
    have hfcase : f=8 ∧ c=16 ∧ exitCarry F.reverse 0=0 := by omega
    rcases hfcase with ⟨rfl,rfl,hFhigh⟩
    have hFlowBound : exitCarry F 0≤1 := exit_bound F 0 (by decide) bF
    have hFlowCases : exitCarry F 0=0 ∨ exitCarry F 0=1 := by omega
    have hw : window (6::6::8::F) 0 0 [5+exitCarry F 0] [] [5]=
        (12::12::16::G)++[10] := by
      rcases hFlowCases with hFlow0|hFlow1
      · simpa [frameWindow,closing43,exitCarry,hFlow0] using h43.2.2.1
      · simpa [frameWindow,closing43,exitCarry,hFlow1] using h43.2.2.1
    rw [odd_window] at hw
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
    have hw' : aligned (6::6::8::F) 0 0++[10+exitCarry F 0]=
        (12::12::16::G)++[10] := by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hw
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw'
    simp at hlast
    have hFlow : exitCarry F 0=0 := by omega
    have himage : aligned (6::6::8::F) 0 0=12::12::16::G := by
      exact List.append_cancel_right (by simpa only [hFlow,Nat.add_zero] using hw')
    have htail : aligned F 0 0=G := by
      simpa [aligned_cons,high_cons,hFhigh] using himage
    exact ⟨F,G,bF,bG,rfl,rfl,hFhigh,hFlow,htail.symm⟩


/-- Every original c5 route has these same phase43–46 words. The actual
phase42 predecessor, complete edges and both finite-tail normalizations
remain explicit for each of the three original laps. -/
theorem first228_phase59_prefix911_prefix11125_phase43_prefix668
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ F G D, bounded F ∧ bounded G ∧ bounded D ∧
      Q ((76*k.val+195)%228)=6::6::8::F ∧
      Q ((76*k.val+196)%228)=12::12::16::G ∧
      Q ((76*k.val+197)%228)=8::6::10::13::D ∧
      Q ((76*k.val+198)%228)=13::1::8::(aligned D 1 0++[10]) ∧
      exitCarry F.reverse 0=0 ∧ exitCarry F 0=0 ∧ G=aligned F 0 0 ∧
      exitCarry D.reverse 0=1 ∧ exitCarry D 1=0 ∧
      Accept closing42 (Q ((76*k.val+194)%228)) (6::6::8::F) ∧
      Accept closing43 (6::6::8::F) (12::12::16::G) ∧
      Accept closing44 (12::12::16::G) (8::6::10::13::D) ∧
      Accept closing45 (8::6::10::13::D)
        (13::1::8::(aligned D 1 0++[10])) := by
  obtain ⟨D,a4,A0,j,J,bD,bF46,bA0,bJ,h45word,h46word,h47word,h48word,
      hDhigh,hDlow,hsmall,hjlo,hjhi,hAhigh,hJhigh,hJlow,heq,htail,
      e44,e45,e46,e47⟩ :=
    first228_phase59_prefix911_prefix11125_phase45_closed_tail Q h k T R h59 h50
  let s : Nat := (76*k.val+194)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm42 : s%76=42 := by dsimp [s]; omega
  have hm43 : (s+1)%76=43 := by dsimp [s]; omega
  have hr1 : (76*k.val+195)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+196)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have e42' : Accept closing42 (Q s) (Q (s+1)) := by
    simpa only [hm42,table42,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have e43' : Accept closing43 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm43,table43,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2,
      Nat.add_assoc] using hl (s+1) hs1
  have e42 : Accept closing42
      (Q ((76*k.val+194)%228)) (Q ((76*k.val+195)%228)) := by
    rw [hr1]
    exact e42'
  have e43 : Accept closing43
      (Q ((76*k.val+195)%228)) (Q ((76*k.val+196)%228)) := by
    rw [hr1,hr2]
    exact e43'
  obtain ⟨F,G,bF,bG,h43word,h44word,hFhigh,hFlow,hG⟩ :=
    phases42_43_44_prefix8610_sources
      (Q ((76*k.val+194)%228)) (Q ((76*k.val+195)%228))
      (Q ((76*k.val+196)%228)) (13::D) e42 e43 e44
  refine ⟨F,G,D,bF,bG,bD,h43word,h44word,h45word,h46word,
    hFhigh,hFlow,hG,hDhigh,hDlow,?_,?_,?_,e45⟩
  · simpa only [h43word] using e42
  · simpa only [h43word,h44word] using e43
  · simpa only [h44word] using e44

#print axioms phases42_43_44_prefix8610_sources
#print axioms first228_phase59_prefix911_prefix11125_phase43_prefix668


/-- The actual phase44 fourth cell and the preceding aligned image retain
the phase43 coefficient and both reverse-carry alternatives together. -/
private theorem eleven_twelve_five_phase43_fourth_scalar
    (f g k t : Nat) (hf : f≤18) (hg : g≤18) (hk : k≤1) (ht : t≤1)
    (hF : (f+k)/10=0) (himage : f%10+(f+k)%10=g)
    (h44 : (g+1)%10+6+(g+t)/10=13) :
    (f=3 ∧ g=6 ∧ k=0 ∧ (g+t)/10=0) ∨
    (f=7 ∧ g=15 ∧ k=1 ∧ (g+t)/10=1) := by
  have hfs : f<10 := by omega
  have hfks : f+k<10 := by omega
  rw [Nat.mod_eq_of_lt hfs,Nat.mod_eq_of_lt hfks] at himage
  have ql : (g+1)/10=0 ∨ (g+1)/10=1 := by omega
  have qr : (g+t)/10=0 ∨ (g+t)/10=1 := by omega
  have dg := Nat.mod_add_div (g+1) 10
  rcases ql with ql|ql <;> rcases qr with qr|qr
  all_goals rw [ql] at dg
  all_goals rw [qr] at h44
  all_goals omega

/-- A full phase44 edge makes the phase43 and phase44 tails nonempty.
Their first coefficients are3/6 or7/15, with the actual remaining reverse
carry0 or1 respectively. The complete aligned remainder is retained. -/
theorem phase44_prefix861013_aligned_fourth_sources
    (F G D : List Nat) (bF : bounded F)
    (hFhigh : exitCarry F.reverse 0=0) (hFlow : exitCarry F 0=0)
    (hG : G=aligned F 0 0)
    (h44 : Accept closing44 (12::12::16::G) (8::6::10::13::D)) :
    ∃ f A g B, bounded A ∧ bounded B ∧ F=f::A ∧ G=g::B ∧
      exitCarry A 0=0 ∧ B=aligned A 0 0 ∧
      ((f=3 ∧ g=6 ∧ exitCarry A.reverse 0=0 ∧ exitCarry G.reverse 1=0) ∨
       (f=7 ∧ g=15 ∧ exitCarry A.reverse 0=1 ∧ exitCarry G.reverse 1=1)) := by
  cases F with
  | nil =>
    have h44nil : Accept closing44 (12::12::16::[]) (8::6::10::13::D) := by
      simpa [hG,aligned] using h44
    have hn := accepted_length closing44 (12::12::16::[])
      (8::6::10::13::D) (by decide) h44nil
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons f A =>
    have hf : f≤18 := bF f (by simp)
    have bA : bounded A := fun x hx => bF x (by simp [hx])
    have hk : exitCarry A.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
    have hqF : (f+exitCarry A.reverse 0)/10=0 := by
      simpa only [high_cons] using hFhigh
    have hfsmall : f<10 := by omega
    have hfdiv : f/10=0 := by omega
    let g : Nat := f%10+(f+exitCarry A.reverse 0)%10
    let B : List Nat := aligned A 0 0
    have hGform : G=g::B := by
      simpa [g,B,aligned_cons,hfdiv] using hG
    have h44' : Accept closing44 (12::12::16::g::B) (8::6::10::13::D) := by
      simpa only [hGform] using h44
    have hg : g≤18 := h44'.1 g (by simp)
    have bB : bounded B := fun x hx => h44'.1 x (by simp [hx])
    have ht : exitCarry B.reverse 1≤1 :=
      exit_bound _ 1 (by decide) (fun x hx => bB x (List.mem_reverse.mp hx))
    have hqG : (g+exitCarry B.reverse 1)/10=0 ∨
        (g+exitCarry B.reverse 1)/10=1 := by omega
    have hp := eleven_twelve_prefix_four closing44
      12 12 16 g 8 6 10 13 B D rfl h44'
    have hd := congrArg (List.drop 3) hp
    have heq : (g+1)%10+6+(g+exitCarry B.reverse 1)/10=13 := by
      rcases hqG with hqG|hqG
      all_goals
        simpa [prefixFrame,closing44,digits,exitCarry,hqG,Nat.add_assoc] using hd
    have hcases := eleven_twelve_five_phase43_fourth_scalar
      f g (exitCarry A.reverse 0) (exitCarry B.reverse 1)
      hf hg hk ht hqF rfl heq
    have hAlow : exitCarry A 0=0 := by
      simpa only [exitCarry,hfdiv] using hFlow
    have hGcarry : exitCarry G.reverse 1=(g+exitCarry B.reverse 1)/10 := by
      rw [hGform]
      exact high_cons g B 1
    refine ⟨f,A,g,B,bA,bB,rfl,hGform,hAlow,rfl,?_⟩
    rcases hcases with ⟨hf0,hg0,hk0,hq0⟩|⟨hf1,hg1,hk1,hq1⟩
    · exact Or.inl ⟨hf0,hg0,hk0,by rw [hGcarry]; exact hq0⟩
    · exact Or.inr ⟨hf1,hg1,hk1,by rw [hGcarry]; exact hq1⟩

/-- The two correlated phase43 fourth-cell alternatives occur on the same
original c5 route. All four actual42–45 edges and the later mixed tail
ports remain part of the necessary contract; no branch is realized here. -/
theorem first228_phase59_prefix911_prefix11125_phase43_fourth_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ f A g B D, bounded A ∧ bounded B ∧ bounded D ∧
      Q ((76*k.val+195)%228)=6::6::8::f::A ∧
      Q ((76*k.val+196)%228)=12::12::16::g::B ∧
      Q ((76*k.val+197)%228)=8::6::10::13::D ∧
      Q ((76*k.val+198)%228)=13::1::8::(aligned D 1 0++[10]) ∧
      exitCarry A 0=0 ∧ B=aligned A 0 0 ∧
      exitCarry D.reverse 0=1 ∧ exitCarry D 1=0 ∧
      ((f=3 ∧ g=6 ∧ exitCarry A.reverse 0=0 ∧
          exitCarry (g::B).reverse 1=0) ∨
       (f=7 ∧ g=15 ∧ exitCarry A.reverse 0=1 ∧
          exitCarry (g::B).reverse 1=1)) ∧
      Accept closing42 (Q ((76*k.val+194)%228)) (6::6::8::f::A) ∧
      Accept closing43 (6::6::8::f::A) (12::12::16::g::B) ∧
      Accept closing44 (12::12::16::g::B) (8::6::10::13::D) ∧
      Accept closing45 (8::6::10::13::D)
        (13::1::8::(aligned D 1 0++[10])) := by
  obtain ⟨F,G,D,bF,bG,bD,h43word,h44word,h45word,h46word,
      hFhigh,hFlow,hG,hDhigh,hDlow,e42,e43,e44,e45⟩ :=
    first228_phase59_prefix911_prefix11125_phase43_prefix668 Q h k T R h59 h50
  obtain ⟨f,A,g,B,bA,bB,hFform,hGform,hAlow,hB,hcases⟩ :=
    phase44_prefix861013_aligned_fourth_sources F G D bF hFhigh hFlow hG e44
  refine ⟨f,A,g,B,D,bA,bB,bD,?_,?_,h45word,h46word,hAlow,hB,
    hDhigh,hDlow,?_,?_,?_,?_,e45⟩
  · simpa only [hFform] using h43word
  · simpa only [hGform] using h44word
  · simpa only [hGform] using hcases
  · simpa only [hFform] using e42
  · simpa only [hFform,hGform] using e43
  · simpa only [hGform] using e44

#print axioms phase44_prefix861013_aligned_fourth_sources
#print axioms first228_phase59_prefix911_prefix11125_phase43_fourth_sources


/-- The full phase44 terminal border fixes its final source coefficient
and the actual forward exit. The finite prefix is arbitrary. -/
private theorem eleven_twelve_five_phase44_right_end
    (P Z : List Nat) (a : Nat)
    (h44 : Accept closing44 (P++[a]) Z) :
    (a=4 ∧ exitCarry (P++[a]) 1=0) ∨
    (a=13 ∧ exitCarry (P++[a]) 1=1) := by
  have ha : a≤18 := h44.1 a (by simp)
  have bP : bounded P := fun x hx => h44.1 x (List.mem_append_left [a] hx)
  have hb : exitCarry P 1≤1 := exit_bound P 1 (by decide) bP
  have hlo := exit_bound (P++[a]) 1 (by decide) h44.1
  have hhi := exit_bound (P++[a]).reverse 1 (by decide)
    (fun x hx => h44.1 x (List.mem_reverse.mp hx))
  have hl : exitCarry (P++[a]) 1=0 ∨ exitCarry (P++[a]) 1=1 := by omega
  have hh : exitCarry (P++[a]).reverse 1=0 ∨
      exitCarry (P++[a]).reverse 1=1 := by omega
  have hw : window (P++[a]) 1 1 [exitCarry (P++[a]) 1]
      [4+exitCarry (P++[a]).reverse 1] []=Z++[5] := by
    have hhr : exitCarry (a::P.reverse) 1=0 ∨
        exitCarry (a::P.reverse) 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append] using hh
    rcases hl with hl|hl <;> rcases hhr with hhr|hhr
    all_goals simpa [frameWindow,closing44,hl,hhr] using h44.2.2.1
  have hlast :
      (window (P++[a]) 1 1 [exitCarry (P++[a]) 1]
        [4+exitCarry (P++[a]).reverse 1] []).getLastD 0=
        exitCarry (P++[a]) 1+(a+1)%10 := by
    unfold window
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,List.append_nil]
    change (List.zipWith (·+·)
      (digits (P++[a]) 1++[exitCarry (P++[a]) 1])
      (([4+exitCarry (a::P.reverse) 1]++
        (digits P.reverse ((a+1)/10)).reverse)++[(a+1)%10])).getLastD 0=_
    rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
    simp
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  change (window (P++[a]) 1 1 [exitCarry (P++[a]) 1]
    [4+exitCarry (P++[a]).reverse 1] []).getLastD 0=
    (Z++[5]).getLastD 0 at he
  rw [hlast,List.getLastD_concat] at he
  have hdiv : exitCarry (P++[a]) 1=(a+exitCarry P 1)/10 := by
    simp only [exit_append,exitCarry]
  have qa : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  rcases hl with hl0|hl1 <;> rcases qa with qa|qa
  all_goals rw [qa] at da
  all_goals omega

/-- The original aligned phase43 tail and complete phase44 border
correlate both terminal coefficients and the forward prefix carry.
The finite middle remains arbitrary and nonempty. -/
theorem phases43_44_prefix861013_terminal_sources
    (F G D : List Nat) (bF : bounded F)
    (hFhigh : exitCarry F.reverse 0=0) (hFlow : exitCarry F 0=0)
    (hG : G=aligned F 0 0)
    (h44 : Accept closing44 (12::12::16::G) (8::6::10::13::D)) :
    ∃ P a, bounded P ∧ bounded (aligned P 0 0) ∧ P≠[] ∧
      F=P++[a] ∧ G=aligned P 0 0++[2*a+exitCarry P 0] ∧
      exitCarry P.reverse 0=0 ∧
      ((a=2 ∧ exitCarry P 0=0 ∧ exitCarry G 1=0) ∨
       (a=6 ∧ exitCarry P 0=1 ∧ exitCarry G 1=1)) := by
  obtain ⟨f,A,g,B,bA,bB,hFform,hGform,hAlow,hB,hfront⟩ :=
    phase44_prefix861013_aligned_fourth_sources F G D bF hFhigh hFlow hG h44
  have hFne : F≠[] := by
    rw [hFform]
    simp
  obtain ⟨P,a,hFlast⟩ : ∃ P a, F=P++[a] := by
    cases hr : F.reverse with
    | nil =>
      have hn : F=[] := by
        have ht := congrArg (fun L : List Nat => L.reverse) hr
        simpa only [List.reverse_reverse,List.reverse_nil] using ht
      exact False.elim (hFne hn)
    | cons a P =>
      refine ⟨P.reverse,a,?_⟩
      have ht := congrArg (fun L : List Nat => L.reverse) hr
      simpa only [List.reverse_reverse,List.reverse_cons] using ht
  have ha : a≤18 := bF a (by rw [hFlast]; simp)
  have bP : bounded P := fun x hx =>
    bF x (by rw [hFlast]; exact List.mem_append_left [a] hx)
  have hu : exitCarry P 0≤1 := exit_bound P 0 (by decide) bP
  have hq : (a+exitCarry P 0)/10=0 := by
    have ht := hFlow
    rw [hFlast] at ht
    simpa only [exit_append,exitCarry] using ht
  have hsum : a+exitCarry P 0<10 := by omega
  have hasmall : a<10 := by omega
  have hadiv : a/10=0 := by omega
  have hz : exitCarry [a].reverse 0=0 := by
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,
      exitCarry,Nat.add_zero,hadiv]
  have himage : aligned [a] (exitCarry P 0) 0=[2*a+exitCarry P 0] := by
    simp [aligned_cons,aligned,exitCarry,
      Nat.mod_eq_of_lt hsum,Nat.mod_eq_of_lt hasmall,
      Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  let b : Nat := 2*a+exitCarry P 0
  have hGlast : G=aligned P 0 0++[b] := by
    rw [hG,hFlast,aligned_append,hz,himage]
  have bS : bounded (aligned P 0 0) := fun x hx =>
    h44.1 x (by simp [hGlast,hx])
  have h44last : Accept closing44
      ((12::12::16::aligned P 0 0)++[b]) (8::6::10::13::D) := by
    simpa only [hGlast,List.cons_append] using h44
  have hlast := eleven_twelve_five_phase44_right_end
    (12::12::16::aligned P 0 0) (8::6::10::13::D) b h44last
  have hexit : exitCarry ((12::12::16::aligned P 0 0)++[b]) 1=
      exitCarry G 1 := by
    rw [hGlast]
    rfl
  rw [hexit] at hlast
  have hcases :
      (a=2 ∧ exitCarry P 0=0 ∧ exitCarry G 1=0) ∨
      (a=6 ∧ exitCarry P 0=1 ∧ exitCarry G 1=1) := by
    dsimp [b] at hlast
    omega
  have hfcase : f=3 ∨ f=7 := by
    rcases hfront with hfront|hfront
    · exact Or.inl hfront.1
    · exact Or.inr hfront.1
  have hPne : P≠[] := by
    intro hp
    have hfa := congrArg (fun L : List Nat => L.headD 0)
      (hFform.symm.trans hFlast)
    simp [hp] at hfa
    omega
  have hPhigh : exitCarry P.reverse 0=0 := by
    have ht := hFhigh
    rw [hFlast] at ht
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,Nat.add_zero,hadiv] using ht
  exact ⟨P,a,bP,bS,hPne,hFlast,hGlast,hPhigh,hcases⟩

/-- Both ends of the same original c5 tail are now constrained. The
middle word and all actual42–45 transitions remain in the statement. -/
theorem first228_phase59_prefix911_prefix11125_phase43_terminal_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50 : Q ((76*k.val+202)%228)=11::12::5::R) :
    ∃ P a D, bounded P ∧ bounded (aligned P 0 0) ∧ bounded D ∧ P≠[] ∧
      Q ((76*k.val+195)%228)=6::6::8::(P++[a]) ∧
      Q ((76*k.val+196)%228)=12::12::16::(aligned P 0 0++[2*a+exitCarry P 0]) ∧
      Q ((76*k.val+197)%228)=8::6::10::13::D ∧
      Q ((76*k.val+198)%228)=13::1::8::(aligned D 1 0++[10]) ∧
      exitCarry P.reverse 0=0 ∧
      ((a=2 ∧ exitCarry P 0=0 ∧
          exitCarry (aligned P 0 0++[2*a+exitCarry P 0]) 1=0) ∨
       (a=6 ∧ exitCarry P 0=1 ∧
          exitCarry (aligned P 0 0++[2*a+exitCarry P 0]) 1=1)) ∧
      exitCarry D.reverse 0=1 ∧ exitCarry D 1=0 ∧
      Accept closing42 (Q ((76*k.val+194)%228)) (6::6::8::(P++[a])) ∧
      Accept closing43 (6::6::8::(P++[a]))
        (12::12::16::(aligned P 0 0++[2*a+exitCarry P 0])) ∧
      Accept closing44 (12::12::16::(aligned P 0 0++[2*a+exitCarry P 0]))
        (8::6::10::13::D) ∧
      Accept closing45 (8::6::10::13::D)
        (13::1::8::(aligned D 1 0++[10])) := by
  obtain ⟨F,G,D,bF,bG,bD,h43word,h44word,h45word,h46word,
      hFhigh,hFlow,hG,hDhigh,hDlow,e42,e43,e44,e45⟩ :=
    first228_phase59_prefix911_prefix11125_phase43_prefix668 Q h k T R h59 h50
  obtain ⟨P,a,bP,bS,hPne,hFlast,hGlast,hPhigh,hcases⟩ :=
    phases43_44_prefix861013_terminal_sources F G D bF hFhigh hFlow hG e44
  refine ⟨P,a,D,bP,bS,bD,hPne,?_,?_,h45word,h46word,hPhigh,?_,
    hDhigh,hDlow,?_,?_,?_,e45⟩
  · simpa only [hFlast] using h43word
  · simpa only [hGlast] using h44word
  · simpa only [hGlast] using hcases
  · simpa only [hFlast] using e42
  · simpa only [hFlast,hGlast] using e43
  · simpa only [hGlast] using e44

#print axioms phases43_44_prefix861013_terminal_sources
#print axioms first228_phase59_prefix911_prefix11125_phase43_terminal_sources

end N228ClosingPrefix85
