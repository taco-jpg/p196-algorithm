import P196.N228ClosingPrefix85.Phase40RemainingSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem four41_three_cell_formula (A T : List Nat) (x y z : Nat)
    (h41 : Accept closing41 A (x::y::z::T)) :
    ∃ a b c F, A=a::b::c::F ∧ bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 ∧
      (a+1)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10=x ∧
      (b+(a+1)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10=y ∧
      (c+(b+(a+1)/10)/10)%10+(c+exitCarry F.reverse 0)%10=z := by
  have hn := accepted_length closing41 A (x::y::z::T) (by decide) h41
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
  have ha : a≤18 := h41.1 a (by simp)
  have hb : b≤18 := h41.1 b (by simp)
  have hc : c≤18 := h41.1 c (by simp)
  have bF : bounded F := fun z hz => h41.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have h41' : Accept f3 (a::b::c::F) (x::y::z::T) := by
    simpa only [closing41,f3] using h41
  have hhi : exitCarry (a::b::c::F).reverse 0=1 := ((accept3 _ _).mp h41').2.1
  have hq : (a+(b+(c+exitCarry F.reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing41 [a,b,c] F
  have hw := h41.2.2.1
  change frameWindow closing41 ([a,b,c]++F)=[]++(x::y::z::T)++[4] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing41 [a,b,c] (exitCarry F.reverse 0)=[x,y,z] := by
    simpa [closing41] using hp.symm
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry F.reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry F.reverse 0)%10]=[x,y,z] := by
    simpa [prefixFrame,closing41,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,F,rfl,bF,ha,hb,hc,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1⟩

private theorem four41_high1_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=1)
    (hh : (a+1)%10+(a+r)%10=1) : a=10 ∧ r=0 := by
  have hd0 := Nat.mod_add_div (a+1) 10
  have hd1 := Nat.mod_add_div (a+r) 10
  have hm0 := Nat.mod_lt (a+1) (by decide : 0<10)
  have hm1 := Nat.mod_lt (a+r) (by decide : 0<10)
  have hlow : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  rcases hlow with hlow|hlow <;> omega

private theorem four41_high10_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=1)
    (hh : (a+1)%10+(a+r)%10=10) : a=14 ∧ r=1 := by
  have hd0 := Nat.mod_add_div (a+1) 10
  have hd1 := Nat.mod_add_div (a+r) 10
  have hm0 := Nat.mod_lt (a+1) (by decide : 0<10)
  have hm1 := Nat.mod_lt (a+r) (by decide : 0<10)
  have hlow : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  rcases hlow with hlow|hlow <;> constructor <;> omega

private theorem four41_high18_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=1)
    (hh : (a+1)%10+(a+r)%10=18) : a=18 ∧ r=1 := by
  have hd0 := Nat.mod_add_div (a+1) 10
  have hd1 := Nat.mod_add_div (a+r) 10
  have hm0 := Nat.mod_lt (a+1) (by decide : 0<10)
  have hm1 := Nat.mod_lt (a+r) (by decide : 0<10)
  have hlow : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  rcases hlow with hlow|hlow <;> constructor <;> omega

private theorem four41_low9_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=0)
    (hh : (a+1)%10+(a+r)%10=9) :
    (a=4 ∧ r=0) ∨ (a=9 ∧ r=0) := by
  have hd0 := Nat.mod_add_div (a+1) 10
  have hd1 := Nat.mod_add_div (a+r) 10
  have hm0 := Nat.mod_lt (a+1) (by decide : 0<10)
  have hm1 := Nat.mod_lt (a+r) (by decide : 0<10)
  have hlow : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  rcases hlow with hlow|hlow
  · left
    constructor <;> omega
  · right
    constructor <;> omega

private theorem four41_low18_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=0)
    (hh : (a+1)%10+(a+r)%10=18) : a=8 ∧ r=1 := by
  have hd0 := Nat.mod_add_div (a+1) 10
  have hd1 := Nat.mod_add_div (a+r) 10
  have hm0 := Nat.mod_lt (a+1) (by decide : 0<10)
  have hm1 := Nat.mod_lt (a+r) (by decide : 0<10)
  have hlow : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  rcases hlow with hlow|hlow <;> constructor <;> omega

/-- The remaining phase42 prefixes have four correlated actual phase41 sources.
The complete incoming edge and both actual suffix carries remain attached. -/
theorem phase41_remaining42_four_sources (Y I : List Nat) (b c : Nat)
    (hbc : (b=1 ∧ c=9 ∧ exitCarry I.reverse 0=0) ∨
      (b=1 ∧ c=18) ∨ (b=10 ∧ c=18))
    (h41 : Accept closing41 Y (10::b::c::I)) :
    ∃ d e K, bounded K ∧ Y=14::d::e::K ∧
      exitCarry (d::e::K).reverse 0=1 ∧
      Accept closing41 (14::d::e::K) (10::b::c::I) ∧
      ((b=1 ∧ c=9 ∧ d=10 ∧ e=4 ∧
          exitCarry I.reverse 0=0 ∧ exitCarry K.reverse 0=0) ∨
       (b=1 ∧ c=9 ∧ d=10 ∧ e=9 ∧
          exitCarry I.reverse 0=0 ∧ exitCarry K.reverse 0=0) ∨
       (b=1 ∧ c=18 ∧ d=10 ∧ e=8 ∧ exitCarry K.reverse 0=1) ∨
       (b=10 ∧ c=18 ∧ d=14 ∧ e=18 ∧ exitCarry K.reverse 0=1)) := by
  obtain ⟨a,d,e,K,rfl,bK,ha,hd,he,hk,hq,h0,h1,h2⟩ :=
    four41_three_cell_formula Y I 10 b c h41
  have hecarry : (e+exitCarry K.reverse 0)/10≤1 := by omega
  have hdcarry : (d+(e+exitCarry K.reverse 0)/10)/10≤1 := by omega
  obtain ⟨ha14,hr1⟩ := four41_high10_scalar
    a ((d+(e+exitCarry K.reverse 0)/10)/10) ha hdcarry hq h0
  subst a
  have h1' : (d+1)%10+(d+(e+exitCarry K.reverse 0)/10)%10=b := by
    simpa using h1
  have hnested : exitCarry (d::e::K).reverse 0=1 := by
    simpa only [high_cons] using hr1
  rcases hbc with ⟨hb1,hc9,hIcarry⟩|⟨hb1,hc18⟩|⟨hb10,hc18⟩
  · subst b
    subst c
    obtain ⟨hd10,he0⟩ := four41_high1_scalar
      d ((e+exitCarry K.reverse 0)/10) hd hecarry hr1 h1'
    subst d
    have h2' : (e+1)%10+(e+exitCarry K.reverse 0)%10=9 := by
      simpa using h2
    rcases four41_low9_scalar e (exitCarry K.reverse 0) he hk he0 h2' with
      ⟨he4,hK0⟩|⟨he9,hK0⟩
    · subst e
      exact ⟨10,4,K,bK,rfl,hnested,h41,
        Or.inl ⟨rfl,rfl,rfl,rfl,hIcarry,hK0⟩⟩
    · subst e
      exact ⟨10,9,K,bK,rfl,hnested,h41,
        Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hIcarry,hK0⟩)⟩
  · subst b
    subst c
    obtain ⟨hd10,he0⟩ := four41_high1_scalar
      d ((e+exitCarry K.reverse 0)/10) hd hecarry hr1 h1'
    subst d
    have h2' : (e+1)%10+(e+exitCarry K.reverse 0)%10=18 := by
      simpa using h2
    obtain ⟨he8,hK1⟩ := four41_low18_scalar
      e (exitCarry K.reverse 0) he hk he0 h2'
    subst e
    exact ⟨10,8,K,bK,rfl,hnested,h41,
      Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hK1⟩))⟩
  · subst b
    subst c
    obtain ⟨hd14,he1⟩ := four41_high10_scalar
      d ((e+exitCarry K.reverse 0)/10) hd hecarry hr1 h1'
    subst d
    have h2' : (e+1)%10+(e+exitCarry K.reverse 0)%10=18 := by
      simpa using h2
    obtain ⟨he18,hK1⟩ := four41_high18_scalar
      e (exitCarry K.reverse 0) he hk he1 h2'
    subst e
    exact ⟨14,18,K,bK,rfl,hnested,h41,
      Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,hK1⟩))⟩

/-- Preserve the original ten-edge chain while classifying its same actual phase41 word. -/
theorem first228_phase50_prefix69_phase41_four_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T) :
    ∃ X Y F G H I U J V W b c d e K,
      bounded X ∧ bounded Y ∧
      bounded F ∧ bounded G ∧ bounded H ∧ bounded I ∧
      bounded U ∧ bounded J ∧ bounded V ∧ bounded W ∧
      Q ((76*k.val+192)%228)=X ∧ Q ((76*k.val+193)%228)=Y ∧
      Q ((76*k.val+194)%228)=10::b::c::I ∧
      Q ((76*k.val+195)%228)=6::2::10::H ∧
      Q ((76*k.val+196)%228)=12::5::0::G ∧
      Q ((76*k.val+197)%228)=8::8::5::F ∧
      Q ((76*k.val+198)%228)=16::10::U ∧
      Q ((76*k.val+199)%228)=14::8::J ∧
      Q ((76*k.val+200)%228)=9::18::V ∧
      Q ((76*k.val+201)%228)=2::9::W ∧
      exitCarry F.reverse 0=0 ∧ exitCarry H.reverse 0=0 ∧
      exitCarry J.reverse 0=1 ∧ exitCarry W.reverse 0=1 ∧
      ((b=1 ∧ c=9 ∧ exitCarry I.reverse 0=0) ∨
       (b=1 ∧ c=18) ∨ (b=10 ∧ c=18)) ∧
      Accept closing40 X Y ∧
      Accept closing41 Y (10::b::c::I) ∧
      Accept closing42 (10::b::c::I) (6::2::10::H) ∧
      Accept closing43 (6::2::10::H) (12::5::0::G) ∧
      Accept closing44 (12::5::0::G) (8::8::5::F) ∧
      Accept closing45 (8::8::5::F) (16::10::U) ∧
      Accept closing46 (16::10::U) (14::8::J) ∧
      Accept closing47 (14::8::J) (9::18::V) ∧
      Accept closing48 (9::18::V) (2::9::W) ∧
      Accept closing49 (2::9::W) (6::9::T) ∧
      bounded K ∧ Y=14::d::e::K ∧
      exitCarry (d::e::K).reverse 0=1 ∧
      Accept closing41 (14::d::e::K) (10::b::c::I) ∧
      ((b=1 ∧ c=9 ∧ d=10 ∧ e=4 ∧
          exitCarry I.reverse 0=0 ∧ exitCarry K.reverse 0=0) ∨
       (b=1 ∧ c=9 ∧ d=10 ∧ e=9 ∧
          exitCarry I.reverse 0=0 ∧ exitCarry K.reverse 0=0) ∨
       (b=1 ∧ c=18 ∧ d=10 ∧ e=8 ∧ exitCarry K.reverse 0=1) ∨
       (b=10 ∧ c=18 ∧ d=14 ∧ e=18 ∧ exitCarry K.reverse 0=1)) := by
  obtain ⟨X,Y,F,G,H,I,U,J,V,W,b,c,bX,bY,bF,bG,bH,bI,bU,bJ,bV,bW,
      hX,hY,hI,hH,hG,hF,hU,hJ,hV,hW,hFcarry,hHcarry,hJcarry,hWcarry,
      hbc,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49⟩ :=
    first228_phase50_prefix69_phase42_head10 Q h k T h50
  obtain ⟨d,e,K,bK,hYp,hKcarry,e41p,hcases⟩ :=
    phase41_remaining42_four_sources Y I b c hbc e41
  exact ⟨X,Y,F,G,H,I,U,J,V,W,b,c,d,e,K,bX,bY,bF,bG,bH,bI,bU,bJ,bV,bW,
    hX,hY,hI,hH,hG,hF,hU,hJ,hV,hW,hFcarry,hHcarry,hJcarry,hWcarry,
    hbc,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49,bK,hYp,hKcarry,e41p,hcases⟩

#print axioms phase41_remaining42_four_sources
#print axioms first228_phase50_prefix69_phase41_four_sources
end N228ClosingPrefix85
