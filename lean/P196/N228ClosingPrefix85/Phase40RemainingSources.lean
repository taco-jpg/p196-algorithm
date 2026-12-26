import P196.N228ClosingPrefix85.Phase42RemainingSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def closing40 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,1,0,[0],[7],[],true,true,[1],[8],[],true,true,[],[2]⟩
def closing41 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,0,[2],[],[2],false,true,[3],[],[2],true,true,[],[4]⟩

theorem table40 : tableFrame 40=closing40 := rfl
theorem table41 : tableFrame 41=closing41 := rfl

private theorem remaining40_phase40_pair_formula (A T : List Nat) (x y : Nat)
    (h40 : Accept closing40 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 1≤1 ∧
      (a+1)%10+(7+(a+(b+exitCarry F.reverse 1)/10)/10)=x ∧
      (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10=y := by
  have hn := accepted_length closing40 A (x::y::T) (by decide) h40
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h40.1 a (by simp)
  have hb : b≤18 := h40.1 b (by simp)
  have bF : bounded F := fun z hz => h40.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have hr : (b+exitCarry F.reverse 1)/10≤1 := by omega
  have he : (a+(b+exitCarry F.reverse 1)/10)/10=0 ∨
      (a+(b+exitCarry F.reverse 1)/10)/10=1 := by omega
  have hp := take_window_prefix closing40 [a,b] F
  have hw := h40.2.2.1
  change frameWindow closing40 ([a,b]++F)=[]++(x::y::T)++[2] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing40 [a,b] (exitCarry F.reverse 1)=[x,y] := by
    simpa [closing40] using hp.symm
  have hp1 :
      [(a+1)%10+(7+(a+(b+exitCarry F.reverse 1)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry F.reverse 1)/10)%10]=[x,y] := by
    rcases he with he|he
    all_goals simpa [prefixFrame,closing40,digits,exitCarry,he] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hp1.1,hp1.2.1⟩

private theorem remaining40_phase41_pair_formula (A T : List Nat) (x y : Nat)
    (h41 : Accept closing41 A (x::y::T)) :
    ∃ a b F, A=a::b::F ∧ bounded F ∧ a≤18 ∧ b≤18 ∧
      exitCarry F.reverse 0≤1 ∧
      (a+(b+exitCarry F.reverse 0)/10)/10=1 ∧
      (a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10=x ∧
      (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10=y := by
  have hn := accepted_length closing41 A (x::y::T) (by decide) h41
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, A=a::b::F := by
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h41.1 a (by simp)
  have hb : b≤18 := h41.1 b (by simp)
  have bF : bounded F := fun z hz => h41.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun z hz => bF z (List.mem_reverse.mp hz))
  have h41' : Accept f3 (a::b::F) (x::y::T) := by
    simpa only [closing41,f3] using h41
  have hhi : exitCarry (a::b::F).reverse 0=1 := ((accept3 _ _).mp h41').2.1
  have hq : (a+(b+exitCarry F.reverse 0)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing41 [a,b] F
  have hw := h41.2.2.1
  change frameWindow closing41 ([a,b]++F)=[]++(x::y::T)++[4] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing41 [a,b] (exitCarry F.reverse 0)=[x,y] := by
    simpa [closing41] using hp.symm
  have hp1 :
      [(a+1)%10+(a+(b+exitCarry F.reverse 0)/10)%10,
       (b+(a+1)/10)%10+(b+exitCarry F.reverse 0)%10]=[x,y] := by
    simpa [prefixFrame,closing41,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,F,rfl,bF,ha,hb,hk,hq,hp1.1,hp1.2.1⟩

private theorem remaining40_phase41_three_cell_formula (A T : List Nat) (x y z : Nat)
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

private theorem remaining40_phase40_no100_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hh : (a+1)%10+(7+(a+(b+k)/10)/10)=10)
    (hs : (b+(a+1)/10)%10+(a+(b+k)/10)%10=0) : False := by
  have hr : (b+k)/10≤1 := by omega
  have hq : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  have hrem : (a+(b+k)/10)%10=0 := by omega
  have hd := Nat.mod_add_div (a+(b+k)/10) 10
  rcases hq with hq|hq
  · have ha0 : a=0 := by omega
    have hr0 : (b+k)/10=0 := by omega
    subst a
    simp [hr0] at hh
  · have hrbit : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
    rcases hrbit with hr0|hr1
    · have ha10 : a=10 := by omega
      subst a
      simp [hr0] at hh
    · have ha9 : a=9 := by omega
      subst a
      simp [hr1] at hh

private theorem remaining40_phase41_head1_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=1)
    (hh : (a+1)%10+(a+r)%10=1) : a=10 ∧ r=0 := by
  have hd0 := Nat.mod_add_div (a+1) 10
  have hd1 := Nat.mod_add_div (a+r) 10
  have hm0 := Nat.mod_lt (a+1) (by decide : 0<10)
  have hm1 := Nat.mod_lt (a+r) (by decide : 0<10)
  have hlow : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  rcases hlow with hlow|hlow <;> omega

private theorem remaining40_phase41_prefix11_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (hq : (a+(b+k)/10)/10=1)
    (hh : (a+1)%10+(a+(b+k)/10)%10=1)
    (hs : (b+(a+1)/10)%10+(b+k)%10=1) : a=10 ∧ b=0 := by
  have hr : (b+k)/10≤1 := by omega
  obtain ⟨ha10,hr0⟩ := remaining40_phase41_head1_scalar a ((b+k)/10) ha hr hq hh
  subst a
  have hs' : (b+1)%10+(b+k)%10=1 := by simpa using hs
  have hd0 := Nat.mod_add_div (b+1) 10
  have hd1 := Nat.mod_add_div (b+k) 10
  have hm0 := Nat.mod_lt (b+1) (by decide : 0<10)
  have hlow : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have hb0 : b=0 := by rcases hlow with hlow|hlow <;> omega
  exact ⟨rfl,hb0⟩

private theorem remaining40_phase41_no11018_scalar (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (hq : (a+(b+(c+k)/10)/10)/10=1)
    (hh : (a+1)%10+(a+(b+(c+k)/10)/10)%10=1)
    (hs : (b+(a+1)/10)%10+(b+(c+k)/10)%10=10)
    (ht : (c+(b+(a+1)/10)/10)%10+(c+k)%10=18) : False := by
  have htcarry : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  obtain ⟨ha10,hr0⟩ := remaining40_phase41_head1_scalar a ((b+(c+k)/10)/10) ha hr hq hh
  subst a
  have hs' : (b+1)%10+(b+(c+k)/10)%10=10 := by simpa using hs
  have hd0 := Nat.mod_add_div (b+1) 10
  have hd1 := Nat.mod_add_div (b+(c+k)/10) 10
  have hm1 := Nat.mod_lt (b+(c+k)/10) (by decide : 0<10)
  have hlow : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  have htbit : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hbc : b=4 ∧ (c+k)/10=1 := by
    rcases hlow with hlow|hlow <;> rcases htbit with htbit|htbit <;> omega
  obtain ⟨hb4,hck1⟩ := hbc
  subst b
  have ht' : c%10+(c+k)%10=18 := by simpa using ht
  have hdc := Nat.mod_add_div c 10
  have hdck := Nat.mod_add_div (c+k) 10
  have hmc := Nat.mod_lt c (by decide : 0<10)
  have hqbit : c/10=0 ∨ c/10=1 := by omega
  rcases hqbit with hqbit|hqbit <;> omega

private theorem remaining40_phase40_no100 (A T : List Nat)
    (h40 : Accept closing40 A (10::0::T)) : False := by
  obtain ⟨a,b,F,hA,bF,ha,hb,hk,hh,hs⟩ :=
    remaining40_phase40_pair_formula A T 10 0 h40
  exact remaining40_phase40_no100_scalar a b (exitCarry F.reverse 1) ha hb hk hh hs

private theorem remaining40_phase41_prefix11_preimage (A T : List Nat)
    (h41 : Accept closing41 A (1::1::T)) :
    ∃ F, A=10::0::F ∧ bounded F := by
  obtain ⟨a,b,F,rfl,bF,ha,hb,hk,hq,hh,hs⟩ :=
    remaining40_phase41_pair_formula A T 1 1 h41
  obtain ⟨ha10,hb0⟩ := remaining40_phase41_prefix11_scalar
    a b (exitCarry F.reverse 0) ha hb hk hq hh hs
  subst a
  subst b
  exact ⟨F,rfl,bF⟩

private theorem remaining40_phase41_no11018 (A T : List Nat)
    (h41 : Accept closing41 A (1::10::18::T)) : False := by
  obtain ⟨a,b,c,F,hA,bF,ha,hb,hc,hk,hq,hh,hs,ht⟩ :=
    remaining40_phase41_three_cell_formula A T 1 10 18 h41
  exact remaining40_phase41_no11018_scalar
    a b c (exitCarry F.reverse 0) ha hb hc hk hq hh hs ht

/-- The two actual earlier edges remove the head1 half of the six phase42 families.
No bound on the length of the remaining tail is assumed. -/
theorem phases40_41_remaining42_head10
    (X Y I : List Nat) (a b c : Nat)
    (h40 : Accept closing40 X Y) (h41 : Accept closing41 Y (a::b::c::I))
    (ha : a=1 ∨ a=10)
    (hbc : (b=1 ∧ c=9 ∧ exitCarry I.reverse 0=0) ∨
      (b=1 ∧ c=18) ∨ (b=10 ∧ c=18)) : a=10 := by
  rcases ha with ha1|ha10
  · subst a
    rcases hbc with ⟨hb1,hc9,hIcarry⟩|⟨hb1,hc18⟩|⟨hb10,hc18⟩
    · subst b
      obtain ⟨F,hY,bF⟩ := remaining40_phase41_prefix11_preimage Y (c::I) h41
      rw [hY] at h40
      exact False.elim (remaining40_phase40_no100 X F h40)
    · subst b
      obtain ⟨F,hY,bF⟩ := remaining40_phase41_prefix11_preimage Y (c::I) h41
      rw [hY] at h40
      exact False.elim (remaining40_phase40_no100 X F h40)
    · subst b
      subst c
      exact False.elim (remaining40_phase41_no11018 Y I h41)
  · exact ha10

/-- Every original phase50 prefix6,9 has phase42 prefix10 with exactly three
necessary correlated second/third-cell cases. The earlier width transport is
inherited from the actual later reverse carry1, and all ten actual edges remain. -/
theorem first228_phase50_prefix69_phase42_head10
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h50 : Q ((76*k.val+202)%228)=6::9::T) :
    ∃ X Y F G H I U J V W b c,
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
      Accept closing49 (2::9::W) (6::9::T) := by
  obtain ⟨F,G,H,I,U,J,V,W,a,b,c,bF,bG,bH,bI,bU,bJ,bV,bW,
      hI,hH,hG,hF,hU,hJ,hV,hW,hFcarry,hHcarry,hJcarry,hWcarry,
      ha,hbc,e42,e43,e44,e45,e46,e47,e48,e49⟩ :=
    first228_phase50_prefix69_phase43_prefix6210 Q h k T h50
  let s := (76*k.val+192)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=40 := by dsimp [s]; omega
  have hm1 : (s+1)%76=41 := by dsimp [s]; omega
  have hi1 : s+1=(76*k.val+193)%228 := by dsimp [s]; omega
  have hi2 : s+2=(76*k.val+194)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have e40 : Accept closing40 (Q s) (Q (s+1)) := by
    simpa only [hm0,table40,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have e41 : Accept closing41 (Q (s+1)) (Q (s+2)) := by
    have hn : s+1+1=s+2 := by omega
    simpa only [hm1,table41,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have ht : Q (s+2)=a::b::c::I := by rw [hi2]; exact hI
  rw [ht] at e41
  have ha10 := phases40_41_remaining42_head10 (Q s) (Q (s+1)) I a b c e40 e41 ha hbc
  subst a
  have hX : Q ((76*k.val+192)%228)=Q s := rfl
  have hY : Q ((76*k.val+193)%228)=Q (s+1) := by rw [hi1]
  exact ⟨Q s,Q (s+1),F,G,H,I,U,J,V,W,b,c,e40.1,e41.1,bF,bG,bH,bI,bU,bJ,bV,bW,
    hX,hY,hI,hH,hG,hF,hU,hJ,hV,hW,hFcarry,hHcarry,hJcarry,hWcarry,
    hbc,e40,e41,e42,e43,e44,e45,e46,e47,e48,e49⟩

#print axioms phases40_41_remaining42_head10
#print axioms first228_phase50_prefix69_phase42_head10
end N228ClosingPrefix85
