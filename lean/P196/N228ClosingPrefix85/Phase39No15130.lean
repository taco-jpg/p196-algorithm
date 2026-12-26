import P196.N228ClosingPrefix85.Phase61Triples

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge N228ClosingPrefix856SixEdges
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

private theorem formula61_three (a b c k : Nat) :
    prefixFrame closing61 [a,b,c] k =
      [a%10+(a+(b+(c+k)/10)/10)%10,
       (b+a/10)%10+(b+(c+k)/10)%10,
       (c+(b+a/10)/10)%10+(c+k)%10] := by
  simp [prefixFrame,closing61,closing71,digits,exitCarry]

private theorem head61_fifteen (a p : Nat)
    (ha : a≤18) (hp : p≤1) (hgate : (a+p)/10=1)
    (hs : a%10+(a+p)%10=15) : a=17 ∧ p=1 := by
  have hd := Nat.mod_add_div a 10
  have he := Nat.mod_add_div (a+p) 10
  rw [hgate] at he
  have hqa : a/10=0 ∨ a/10=1 := by omega
  rcases hqa with hqa|hqa <;> rw [hqa] at hd <;> omega

private theorem second61_four_thirteen_six (b q y : Nat)
    (hb : b≤18) (hq : q≤1) (hgate : (b+q)/10=1)
    (hy : y=4 ∨ y=13 ∨ y=6)
    (hs : (b+1)%10+(b+q)%10=y) :
    (y=4 ∧ b=11 ∧ q=1) ∨
      (y=13 ∧ b=16 ∧ q=0) ∨ (y=6 ∧ b=12 ∧ q=1) := by
  have hb9 : 9≤b := by omega
  by_cases hb10 : 10≤b
  · have hdiv : (b+1)/10=1 := by omega
    have hd := Nat.mod_add_div (b+1) 10
    have he := Nat.mod_add_div (b+q) 10
    rw [hdiv] at hd
    rw [hgate] at he
    rcases hy with rfl|rfl|rfl <;> omega
  · have hb' : b=9 := by omega
    subst b
    have hq' : q=1 := by omega
    subst q
    rcases hy with rfl|rfl|rfl <;> simp at hs

private theorem phase61_target15_data (P T : List Nat) (B C : Nat)
    (h61 : Accept closing61 P (15::B::C::T)) :
    ∃ b c F, P=17::b::c::F ∧ bounded F ∧ b≤18 ∧ c≤18 ∧
      exitCarry F.reverse 0≤1 ∧ (b+(c+exitCarry F.reverse 0)/10)/10=1 ∧
      (b+1)%10+(b+(c+exitCarry F.reverse 0)/10)%10=B ∧
      (c+(b+1)/10)%10+(c+exitCarry F.reverse 0)%10=C := by
  obtain ⟨a,b,c,F,rfl⟩ := source_three closing61 P T 15 B C (by decide) h61
  have ha : a≤18 := h61.1 a (by simp)
  have hb : b≤18 := h61.1 b (by simp)
  have hc : c≤18 := h61.1 c (by simp)
  have bF : bounded F := fun v hv => h61.1 v (by simp [hv])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun v hv => bF v (List.mem_reverse.mp hv))
  have hfull := exit_bound (a::b::c::F).reverse 0 (by decide)
    (fun v hv => h61.1 v (List.mem_reverse.mp hv))
  have hne : exitCarry (a::b::c::F).reverse 0≠0 := by
    intro hz
    have hg := h61.2.1
    change (if exitCarry (a::b::c::F).reverse 0=0 then false else true)=true at hg
    rw [hz] at hg
    simp at hg
  have hg : exitCarry (a::b::c::F).reverse 0=1 := by omega
  rw [high_cons,high_cons,high_cons] at hg
  have hp := prefix_three closing61 a b c 15 B C F T rfl h61
  change prefixFrame closing61 [a,b,c] (exitCarry F.reverse 0)=[15,B,C] at hp
  rw [formula61_three] at hp
  simp only [List.cons.injEq] at hp
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbp : (b+(c+exitCarry F.reverse 0)/10)/10≤1 := by omega
  obtain ⟨rfl,hbp1⟩ :=
    head61_fifteen a ((b+(c+exitCarry F.reverse 0)/10)/10) ha hbp hg hp.1
  have hsecond : (b+1)%10+(b+(c+exitCarry F.reverse 0)/10)%10=B := by
    simpa only [Nat.reduceDiv] using hp.2.1
  have hthird : (c+(b+1)/10)%10+(c+exitCarry F.reverse 0)%10=C := by
    simpa only [Nat.reduceDiv] using hp.2.2.1
  exact ⟨b,c,F,rfl,bF,hb,hc,hk,hbp1,hsecond,hthird⟩

/-- The actual phase39 frame cannot output15,13,0. Its high guard forces
source head17 and then source second16, so a zero third output is impossible.
The private helpers above are verbatim reuse from accepted Phase61Triples. -/
theorem phase39_no_prefix15130 (P T : List Nat)
    (h39 : Accept (tableFrame 39) P (15::13::0::T)) : False := by
  have hf : tableFrame 39=closing61 := rfl
  have h61 : Accept closing61 P (15::13::0::T) := by
    simpa only [hf] using h39
  obtain ⟨b,c,F,hP,bF,hb,hc,hk,hgate,hsecond,hthird⟩ :=
    phase61_target15_data P T 13 0 h61
  have hq : (c+exitCarry F.reverse 0)/10≤1 := by omega
  have hbq : b=16 ∧ (c+exitCarry F.reverse 0)/10=0 := by
    have hh := second61_four_thirteen_six b ((c+exitCarry F.reverse 0)/10) 13
      hb hq hgate (Or.inr (Or.inl rfl)) hsecond
    rcases hh with ⟨hy,hb',hq'⟩|⟨hy,hb',hq'⟩|⟨hy,hb',hq'⟩ <;> omega
  obtain ⟨rfl,hq0⟩ := hbq
  change (c+1)%10+(c+exitCarry F.reverse 0)%10=0 at hthird
  have hd := Nat.mod_add_div (c+exitCarry F.reverse 0) 10
  rw [hq0] at hd
  have hz : c+exitCarry F.reverse 0=0 := by omega
  have hc0 : c=0 := by omega
  have hk0 : exitCarry F.reverse 0=0 := by omega
  simpa [hc0,hk0] using hthird

/-- The forbidden target is excluded at the actual phase40 word of
each independent original lap. There is no width or equal-lap premise. -/
theorem first228_phase192_no_prefix15130
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) :
    Q ((76*k.val+192)%228)≠15::13::0::T := by
  intro ht
  let s : Nat := (76*k.val+191)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=39 := by dsimp [s]; omega
  have hr : (76*k.val+192)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept (tableFrame 39) (Q s) (Q (s+1)) := by
    simpa only [hm,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have ht' : Q (s+1)=15::13::0::T := by simpa only [hr] using ht
  rw [ht'] at he
  exact phase39_no_prefix15130 (Q s) T he

#print axioms phase39_no_prefix15130
#print axioms first228_phase192_no_prefix15130
end N228ClosingPrefix85
