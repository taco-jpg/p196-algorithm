import P196.N228ClosingPrefix85.Phase60RemainingBounds

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The complete literal phase59 frame, including its actual reverse-exit
gate and right border10. Its source-head9 branch is retained. -/
def closing59 : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,0,0,[5],[],[5],false,true,[6],[],[5],true,true,[],[10]⟩

theorem table59 : tableFrame 59=closing59 := rfl

private theorem phase59_source_two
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

private theorem phase59_prefix_two
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b x y : Nat) (A T : List Nat) (hf : f.targetLeft=[])
    (h : Accept f (a::b::A) (x::y::T)) :
    prefixFrame f [a,b] (exitCarry A.reverse f.highIn)=[x,y] := by
  have hp := take_window_prefix f [a,b] A
  have hw := h.2.2.1
  change frameWindow f ([a,b]++A)=f.targetLeft++(x::y::T)++f.targetRight at hw
  rw [hw] at hp
  simpa [hf] using hp.symm

private theorem formula59_two (a b k : Nat) :
    prefixFrame closing59 [a,b] k =
      [a%10+(a+(b+k)/10)%10,
       (b+a/10)%10+(b+k)%10] := by
  simp [prefixFrame,closing59,digits,exitCarry]

private theorem formula59_three (a b c k : Nat) :
    prefixFrame closing59 [a,b,c] k =
      [a%10+(a+(b+(c+k)/10)/10)%10,
       (b+a/10)%10+(b+(c+k)/10)%10,
       (c+(b+a/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,closing59,digits,exitCarry]

private theorem head59_nine (a q : Nat)
    (ha : a≤18) (hq : q≤1) (hgate : (a+q)/10=1)
    (hs : a%10+(a+q)%10=9) : (a=9 ∨ a=14) ∧ q=1 := by
  have hd := Nat.mod_add_div a 10
  have he := Nat.mod_add_div (a+q) 10
  rw [hgate] at he
  have hqa : a/10=0 ∨ a/10=1 := by omega
  rcases hqa with hqa|hqa <;> rw [hqa] at hd <;> omega

private theorem second59_zero (b k y : Nat)
    (hb : b≤18) (hk : k≤1) (hgate : (b+k)/10=1)
    (hy : y=3 ∨ y=7)
    (hs : b%10+(b+k)%10=y) :
    b=(y+19)/2 ∧ k=1 := by
  have hd := Nat.mod_add_div b 10
  have he := Nat.mod_add_div (b+k) 10
  rw [hgate] at he
  have hq : b/10=0 ∨ b/10=1 := by omega
  rcases hq with hq|hq <;> rw [hq] at hd <;>
    rcases hy with rfl|rfl <;> omega

private theorem second59_one (b k y : Nat)
    (hb : b≤18) (hk : k≤1) (hgate : (b+k)/10=1)
    (hy : y=3 ∨ y=7)
    (hs : (b+1)%10+(b+k)%10=y) :
    b=(y+19)/2 ∧ k=0 := by
  have hd := Nat.mod_add_div (b+1) 10
  have he := Nat.mod_add_div (b+k) 10
  rw [hgate] at he
  have hq : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
  rcases hq with hq|hq <;> rw [hq] at hd <;>
    rcases hy with rfl|rfl <;> omega

private theorem phase59_pair_data (P T : List Nat) (y : Nat)
    (hy : y=3 ∨ y=7)
    (h59 : Accept closing59 P (9::y::T)) :
    ∃ F, bounded F ∧
      ((P=9::((y+19)/2)::F ∧ exitCarry F.reverse 0=1) ∨
       (P=14::((y+19)/2)::F ∧ exitCarry F.reverse 0=0)) := by
  obtain ⟨a,b,F,rfl⟩ :=
    phase59_source_two closing59 P T 9 y (by decide) h59
  have ha : a≤18 := h59.1 a (by simp)
  have hb : b≤18 := h59.1 b (by simp)
  have bF : bounded F := fun v hv => h59.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hfull := exit_bound (a::b::F).reverse 0 (by decide)
    (fun v hv => h59.1 v (List.mem_reverse.mp hv))
  have hne : exitCarry (a::b::F).reverse 0≠0 := by
    intro hz
    have hg := h59.2.1
    change (if exitCarry (a::b::F).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::F).reverse 0=1 := by omega
  rw [high_cons,high_cons] at hg
  have hp := phase59_prefix_two closing59 a b 9 y F T rfl h59
  change prefixFrame closing59 [a,b] (exitCarry F.reverse 0)=[9,y] at hp
  rw [formula59_two] at hp
  simp only [List.cons.injEq] at hp
  have hq : (b+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨haCase,hq1⟩ :=
    head59_nine a ((b+exitCarry F.reverse 0)/10) ha hq hg hp.1
  rcases haCase with rfl|rfl
  · have hs : b%10+(b+exitCarry F.reverse 0)%10=y := by
      simpa using hp.2.1
    obtain ⟨hbEq,hk1⟩ :=
      second59_zero b (exitCarry F.reverse 0) y hb hk hq1 hy hs
    exact ⟨F,bF,Or.inl ⟨by rw [hbEq],hk1⟩⟩
  · have hs : (b+1)%10+(b+exitCarry F.reverse 0)%10=y := by
      simpa using hp.2.1
    obtain ⟨hbEq,hk0⟩ :=
      second59_one b (exitCarry F.reverse 0) y hb hk hq1 hy hs
    exact ⟨F,bF,Or.inr ⟨by rw [hbEq],hk0⟩⟩

/-- The complete phase59 edge into9,3 permits both physical source heads.
Each alternative retains its own actual reverse-input0 remainder carry. -/
theorem phase59_prefix93_sources (P T : List Nat)
    (h59 : Accept closing59 P (9::3::T)) :
    ∃ F, bounded F ∧
      ((P=9::11::F ∧ exitCarry F.reverse 0=1) ∨
       (P=14::11::F ∧ exitCarry F.reverse 0=0)) := by
  simpa using phase59_pair_data P T 3 (Or.inl rfl) h59

/-- The corresponding9,7 output has second source cell13. In particular,
the source9 branch cannot be removed by selecting a carry independently. -/
theorem phase59_prefix97_sources (P T : List Nat)
    (h59 : Accept closing59 P (9::7::T)) :
    ∃ F, bounded F ∧
      ((P=9::13::F ∧ exitCarry F.reverse 0=1) ∨
       (P=14::13::F ∧ exitCarry F.reverse 0=0)) := by
  simpa using phase59_pair_data P T 7 (Or.inr rfl) h59

private theorem third59_high (c k : Nat)
    (hc : c≤18) (hk : k≤1) (hgate : (c+k)/10=1)
    (hs : (c+1)%10+(c+k)%10=9) : c=14 ∧ k=0 := by
  have hd := Nat.mod_add_div (c+1) 10
  have he := Nat.mod_add_div (c+k) 10
  rw [hgate] at he
  have hq : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
  rcases hq with hq|hq <;> rw [hq] at hd <;> omega

private theorem third59_low (c k : Nat)
    (hc : c≤18) (hk : k≤1) (hgate : (c+k)/10=0)
    (hs : (c+1)%10+(c+k)%10=9) : (c=4 ∨ c=9) ∧ k=0 := by
  have hc9 : c≤9 := by omega
  by_cases h9 : c=9
  · subst c
    exact ⟨Or.inr rfl,by omega⟩
  · have hc8 : c≤8 := by omega
    have hq : (c+1)/10=0 := by omega
    have hd := Nat.mod_add_div (c+1) 10
    have he := Nat.mod_add_div (c+k) 10
    rw [hq] at hd
    rw [hgate] at he
    exact ⟨Or.inl (by omega),by omega⟩

private theorem third59_cell (a c : Nat) (F T : List Nat)
    (ha : a=9 ∨ a=14)
    (h59 : Accept closing59 (a::13::c::F) (9::7::9::T)) :
    (c+1)%10+(c+exitCarry F.reverse 0)%10=9 := by
  have hp := take_window_prefix closing59 [a,13,c] F
  have hw := h59.2.2.1
  change frameWindow closing59 ([a,13,c]++F)=[]++(9::7::9::T)++[10] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing59 [a,13,c] (exitCarry F.reverse 0)=[9,7,9] := by
    simpa [closing59] using hp.symm
  rw [formula59_three] at hp'
  simp only [List.cons.injEq] at hp'
  rcases ha with rfl|rfl <;> simpa using hp'.2.2.1

/-- A third physical target cell9 narrows the same phase59 source to
three correlated triples. The remaining high carry is0 in every case. -/
theorem phase59_prefix979_sources (P T : List Nat)
    (h59 : Accept closing59 P (9::7::9::T)) :
    ∃ F, bounded F ∧ exitCarry F.reverse 0=0 ∧
      (P=9::13::14::F ∨ P=14::13::4::F ∨ P=14::13::9::F) := by
  obtain ⟨U,bU,hCases⟩ := phase59_prefix97_sources P (9::T) h59
  rcases hCases with ⟨rfl,hU1⟩|⟨rfl,hU0⟩
  · cases U with
    | nil =>
      have hn := accepted_length closing59 [9,13] (9::7::9::T) (by decide) h59
      simp only [List.length_cons,List.length_nil] at hn
      omega
    | cons c F =>
      have hc : c≤18 := bU c (by simp)
      have bF : bounded F := fun v hv => bU v (by simp [hv])
      have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
        (fun v hv => bF v (List.mem_reverse.mp hv))
      rw [high_cons] at hU1
      have hs := third59_cell 9 c F T (Or.inl rfl) h59
      obtain ⟨rfl,hk0⟩ := third59_high c _ hc hk hU1 hs
      exact ⟨F,bF,hk0,Or.inl rfl⟩
  · cases U with
    | nil =>
      have hn := accepted_length closing59 [14,13] (9::7::9::T) (by decide) h59
      simp only [List.length_cons,List.length_nil] at hn
      omega
    | cons c F =>
      have hc : c≤18 := bU c (by simp)
      have bF : bounded F := fun v hv => bU v (by simp [hv])
      have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
        (fun v hv => bF v (List.mem_reverse.mp hv))
      rw [high_cons] at hU0
      have hs := third59_cell 14 c F T (Or.inr rfl) h59
      obtain ⟨hcCases,hk0⟩ := third59_low c _ hc hk hU0 hs
      rcases hcCases with rfl|rfl
      · exact ⟨F,bF,hk0,Or.inr (Or.inl rfl)⟩
      · exact ⟨F,bF,hk0,Or.inr (Or.inr rfl)⟩

/-- Consecutive actual phases59 and60 keep the same intervening word
and both remainder carries when the final target begins17,17. -/
theorem phase59_phase60_prefix1717_sources
    (P R T : List Nat) (x : Nat)
    (h59 : Accept closing59 P R)
    (h60 : Accept closing60 R (17::17::x::T)) :
    ∃ F G, bounded F ∧ bounded G ∧ R=9::7::9::F ∧
      exitCarry F.reverse 1=1 ∧ exitCarry G.reverse 0=0 ∧
      (P=9::13::14::G ∨ P=14::13::4::G ∨ P=14::13::9::G) := by
  obtain ⟨F,hR,bF,hF⟩ := phase60_prefix1717_source R T x h60
  have he : Accept closing59 P (9::7::9::F) := by
    simpa only [hR] using h59
  obtain ⟨G,bG,hG,hP⟩ := phase59_prefix979_sources P F he
  exact ⟨F,G,bF,bG,hR,hF,hG,hP⟩

/-- The phase59 pair alternatives apply separately at every original lap.
No fixed width or leading85 premise is imposed. -/
theorem first228_phase60_nine_pair_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (y : Nat) (hy : y=3 ∨ y=7)
    (h60 : Q ((76*k.val+212)%228)=9::y::T) :
    ∃ F, bounded F ∧
      ((Q ((76*k.val+211)%228)=9::((y+19)/2)::F ∧ exitCarry F.reverse 0=1) ∨
       (Q ((76*k.val+211)%228)=14::((y+19)/2)::F ∧ exitCarry F.reverse 0=0)) := by
  let s : Nat := (76*k.val+211)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=59 := by dsimp [s]; omega
  have hr : (76*k.val+212)%228=s+1 := by dsimp [s]; omega
  have ht : Q (s+1)=9::y::T := by simpa only [hr] using h60
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing59 (Q s) (9::y::T) := by
    simpa only [hm,table59,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1,ht]
      using hl s hs
  exact phase59_pair_data (Q s) T y hy he

/-- The same two-edge restriction is transported to indices211,212,213
of each independent original lap, preserving both physical tails. -/
theorem first228_phase61_prefix1717_earlier_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (x : Nat)
    (h61 : Q ((76*k.val+213)%228)=17::17::x::T) :
    ∃ F G, bounded F ∧ bounded G ∧
      Q ((76*k.val+212)%228)=9::7::9::F ∧
      exitCarry F.reverse 1=1 ∧ exitCarry G.reverse 0=0 ∧
      (Q ((76*k.val+211)%228)=9::13::14::G ∨
       Q ((76*k.val+211)%228)=14::13::4::G ∨
       Q ((76*k.val+211)%228)=14::13::9::G) := by
  let s : Nat := (76*k.val+211)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=59 := by dsimp [s]; omega
  have hm1 : (s+1)%76=60 := by dsimp [s]; omega
  have hr1 : (76*k.val+212)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+213)%228=s+2 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he59 : Accept closing59 (Q s) (Q (s+1)) := by
    simpa only [hm0,table59,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he60 : Accept closing60 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table60,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=17::17::x::T := by simpa only [hr2] using h61
  have he : Accept closing60 (Q (s+1)) (17::17::x::T) := by
    simpa only [ht] using he60
  simpa only [hr1] using
    phase59_phase60_prefix1717_sources (Q s) (Q (s+1)) T x he59 he

/-- A concrete local two-edge witness preserves the source9 boundary
case even with the adjacent phase60 edge. This does not construct First228. -/
example :
    Accept closing59 [9,11,11,5] [9,3,3,11] ∧
    Accept closing60 [9,3,3,11] [13,6,5,3] := by
  constructor <;>
    simp [Accept,bounded,frameWindow,closing59,closing60,
      N152CarrySeparation.window,digits,exitCarry]

#print axioms phase59_prefix93_sources
#print axioms phase59_prefix97_sources
#print axioms phase59_prefix979_sources
#print axioms phase59_phase60_prefix1717_sources
#print axioms first228_phase60_nine_pair_sources
#print axioms first228_phase61_prefix1717_earlier_sources
end N228ClosingPrefix85
