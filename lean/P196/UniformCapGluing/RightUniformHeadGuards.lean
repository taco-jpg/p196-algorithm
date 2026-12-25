import P196.UniformCapGluing.HeadAdvance
import P196.UniformCapGluing.RightPeriodSplit
import P196.UniformCapAccounting.AutomaticWidth

/-!
Source-only symbolic elimination of actual head-carry guards.
The one-edge consequences reuse the published normalization equations.
The three-edge result uses a later physical moving-head pin to force an
earlier stationary-low carry. No transition enumeration is introduced.

The conclusions concern specified actual prefixes and actual successive
rows. They do not assert preservation of the whole prefix, all-phase
uniform heads, cap existence, or entry of the ordinary orbit of196.
-/
namespace N76RightUniformHeadGuards
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing

set_option warningAsError true
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Two actual uniform free cells force a uniform next first cell at
either stationary alignment. The remaining inward carry is unrestricted. -/
theorem accepted_stationary_uniform_pair_head
    (f : CapFrame) (H : Bool) (u c d y : Nat) (T Z : List Nat)
    (hu : u≤18) (hr : ∀ b, b≤1 → (u+b)/10=c)
    (hd : (u+c)%10=d) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=0)
    (hcap : Accept (rightFrame f c d (d+d))
      ([u,u]++(u::u::T)) ([d+d,d+d]++(y::Z))) :
    y=d+d := by
  have hc : c≤1 := by have h := hr 0 (by decide); omega
  have hTr : bounded T.reverse := by
    intro a ha
    exact hcap.1 a (by simp [List.mem_reverse.mp ha])
  have hk := exit_bound T.reverse f.highIn hh hTr
  have hcarry : exitCarry (u::T).reverse f.highIn=c := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    exact hr _ hk
  have he := (accepted_right_head_equations f H false u c d u y (u::T) Z
    hu hr hd hh hH hM hcap).2
  simpa only [hcarry,hr c hc,hd,Bool.false_eq_true,↓reduceIte,ite_self] using he

/-- At a high moving frame, two uniform free cells already suffice.
The signed-nine alternatives collapse to the actual uniform coefficient. -/
theorem accepted_high_moving_uniform_pair_head
    (f : CapFrame) (u c d y : Nat) (T Z : List Nat)
    (hu : u≤18) (hr : ∀ b, b≤1 → (u+b)/10=c)
    (hd : (u+c)%10=d) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=1) (hM : f.targetLeft.length=1)
    (hcap : Accept (rightFrame f c d (d+d))
      ([u,u]++(u::u::T)) ([d+d,d+d]++(y::Z))) :
    y=d+d := by
  have hc : c≤1 := by have h := hr 0 (by decide); omega
  have hTr : bounded T.reverse := by
    intro a ha
    exact hcap.1 a (by simp [List.mem_reverse.mp ha])
  have hk := exit_bound T.reverse f.highIn hh hTr
  have he := (accepted_right_advancing_head f true u c d u u y T Z
    hu hr hd hh hH hM hcap).2
  simpa only [hr _ hk,hr c hc,hd,Bool.true_eq,↓reduceIte] using he

/-- Three actual uniform free cells force a uniform next first cell at
either moving alignment. The third cell resets the carry needed by the
unshifted moving case; no carry is selected independently of the word. -/
theorem accepted_moving_uniform_triple_head
    (f : CapFrame) (H : Bool) (u c d y : Nat) (T Z : List Nat)
    (hu : u≤18) (hr : ∀ b, b≤1 → (u+b)/10=c)
    (hd : (u+c)%10=d) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=1)
    (hcap : Accept (rightFrame f c d (d+d))
      ([u,u]++(u::u::u::T)) ([d+d,d+d]++(y::Z))) :
    y=d+d := by
  have hc : c≤1 := by have h := hr 0 (by decide); omega
  have hTr : bounded T.reverse := by
    intro a ha
    exact hcap.1 a (by simp [List.mem_reverse.mp ha])
  have hk := exit_bound T.reverse f.highIn hh hTr
  have hcarry : exitCarry (u::T).reverse f.highIn=c := by
    simp only [List.reverse_cons,exit_append,exitCarry]
    exact hr _ hk
  have he := (accepted_right_advancing_head f H u c d u u y (u::T) Z
    hu hr hd hh hH hM hcap).2
  simpa only [hcarry,hr c hc,hd,ite_self] using he

/-- Three shared original rows discharge a stationary-low carry guard.
The first edge is stationary low, the next stationary high, and the third
unshifted moving. The first source head is uniform; no second uniform
source cell is assumed. The later moving pin supplies the necessary
uniform target of the middle edge.

Both successors are the genuine modulo228 successors. In particular the
pattern at225,226,227 consumes the real closing edge227-to0. No equality
between the two114-step halves, common width, or left cap is assumed. -/
theorem right228_low_guard_before_unshifted_move
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t s r x y : Nat) (A B C : List Nat)
    (ht : t<228) (hsucc : s=(t+1)%228) (rsucc : r=(s+1)%228)
    (hsource : R t=sixValue rotation t::A)
    (hmiddle : R s=x::B) (hlater : R r=y::C)
    (hH0 : (tableFrame (t%76)).highLeft0.length=0)
    (hM0 : (tableFrame (t%76)).targetLeft.length=0)
    (hH1 : (tableFrame (s%76)).highLeft0.length=1)
    (hM1 : (tableFrame (s%76)).targetLeft.length=0)
    (hH2 : (tableFrame (r%76)).highLeft0.length=0)
    (hM2 : (tableFrame (r%76)).targetLeft.length=1) :
    x=sixValue rotation s ∧
      exitCarry A.reverse (tableFrame (t%76)).highIn=sixCarry rotation t := by
  have hs : s<228 := by rw [hsucc]; exact Nat.mod_lt _ (by decide)
  have hrt : r<228 := by rw [rsucc]; exact Nat.mod_lt _ (by decide)
  have v01 : sixValue rotation s=sixDigit rotation t+sixDigit rotation t := by
    rw [hsucc]
    exact six_next228 rotation t
  have v12 : sixValue rotation r=sixDigit rotation s+sixDigit rotation s := by
    rw [rsucc]
    exact six_next228 rotation s
  have cap0 := h t ht
  rw [←hsucc,hsource,hmiddle,v01] at cap0
  have cap1 := h s hs
  rw [←rsucc,hmiddle,hlater,v12] at cap1
  have cap2 := h r hrt
  rw [hlater,six_next228] at cap2
  have shape0 := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have shape1 := table_shape (s%76) (Nat.mod_lt _ (by decide))
  have shape2 := table_shape (r%76) (Nat.mod_lt _ (by decide))
  have hAr : bounded A.reverse := by
    intro a ha
    exact cap0.1 a (by simp [List.mem_reverse.mp ha])
  have hBr : bounded B.reverse := by
    intro a ha
    exact cap1.1 a (by simp [List.mem_reverse.mp ha])
  have beta0 := exit_bound A.reverse (tableFrame (t%76)).highIn shape0.highIn hAr
  have beta1 := exit_bound B.reverse (tableFrame (s%76)).highIn shape1.highIn hBr
  have hx : x≤18 := cap1.1 x (by simp)
  have hc0 : sixCarry rotation t≤1 := by
    have hu := six_bound rotation t
    have hz := six_reset rotation t 0 (by decide)
    omega
  have resetC := six_reset rotation t (sixCarry rotation t) hc0
  have resetB := six_reset rotation t
    (exitCarry A.reverse (tableFrame (t%76)).highIn) beta0
  have digit0 :
      (sixValue rotation t+sixCarry rotation t)%10=sixDigit rotation t := rfl
  have eq0 := (accepted_right_head_equations (tableFrame (t%76)) false false
    (sixValue rotation t) (sixCarry rotation t) (sixDigit rotation t)
    (sixValue rotation t) x A B (six_bound rotation t) (six_reset rotation t)
    rfl shape0.highIn hH0 hM0 cap0).2
  have lowEq :
      x=(sixValue rotation t+sixCarry rotation t)%10+
        (sixValue rotation t+exitCarry A.reverse (tableFrame (t%76)).highIn)%10 := by
    simpa only [Bool.false_eq_true,↓reduceIte] using eq0
  have linearEq :
      x+sixCarry rotation t=sixValue rotation s+
        exitCarry A.reverse (tableFrame (t%76)).highIn := by
    rw [v01]
    omega
  have pin := accepted_right_head_pin (tableFrame (r%76))
    (sixValue rotation r) (sixCarry rotation r) (sixDigit rotation r)
    y C (R ((r+1)%228)) (six_bound rotation r) (six_reset rotation r)
    rfl shape2.highIn hH2 hM2 cap2
  have hy : y=sixDigit rotation s+sixDigit rotation s := pin.1.trans v12
  have eq1 := (accepted_right_head_equations (tableFrame (s%76)) true false
    (sixValue rotation s) (sixCarry rotation s) (sixDigit rotation s)
    x y B C (six_bound rotation s) (six_reset rotation s)
    rfl shape1.highIn hH1 hM1 cap1).2
  have highEq :
      y=(x+sixCarry rotation s)%10+
        (sixValue rotation s+
          (x+exitCarry B.reverse (tableFrame (s%76)).highIn)/10)%10 := by
    simpa only [Bool.true_eq,Bool.false_eq_true,↓reduceIte] using eq1
  have options := (shifted_head_arithmetic
    (sixValue rotation s) (sixCarry rotation s) (sixDigit rotation s)
    x (exitCarry B.reverse (tableFrame (s%76)).highIn)
    (six_bound rotation s) (six_reset rotation s) rfl hx beta1).mp
      (highEq.symm.trans hy)
  have hxuniform : x=sixValue rotation s := by
    rcases options.1 with he|he|he <;> omega
  exact ⟨hxuniform,by omega⟩


private theorem opening_stationary_equations
    (R : Nat → List Nat) (h : Right228 R 0)
    (X : Nat → Nat) (T : Nat → List Nat)
    (hword : ∀ i, i≤7 → R i=X i::T i)
    (t : Nat) (ht : t<7) (H : Bool)
    (hH : (tableFrame (t%76)).highLeft0.length=if H then 1 else 0)
    (hM : (tableFrame (t%76)).targetLeft.length=0) :
    (H=false → (X t+exitCarry (T t).reverse (tableFrame (t%76)).highIn)/10=
      sixCarry 0 t) ∧
    X (t+1)=(X t+sixCarry 0 t)%10+
      (if H then
        (sixValue 0 t+
          (X t+exitCarry (T t).reverse (tableFrame (t%76)).highIn)/10)%10
       else (X t+exitCarry (T t).reverse (tableFrame (t%76)).highIn)%10) := by
  have ht228 : t<228 := by omega
  have hn : (t+1)%228=t+1 := Nat.mod_eq_of_lt (by omega)
  have hv := six_next228 0 t
  rw [hn] at hv
  have cap := h t ht228
  rw [hn,hword t (by omega),hword (t+1) (by omega),hv] at cap
  have shape := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have he := accepted_right_head_equations (tableFrame (t%76)) H false
    (sixValue 0 t) (sixCarry 0 t) (sixDigit 0 t)
    (X t) (X (t+1)) (T t) (T (t+1))
    (six_bound 0 t) (six_reset 0 t) rfl shape.highIn hH hM cap
  simpa only [Bool.false_eq_true,↓reduceIte] using he

/-- Small symbolic arithmetic context for the opening block. No physical
row expression or closed transition table is reduced by this proof. -/
private theorem opening_arithmetic
    (X b : Nat → Nat)
    (bounds : ∀ i, i≤7 → X i≤18 ∧ b i≤1)
    (hroot : X 0=2) (x7 : X 7=4)
    (eq0 : X 1=(X 0+0)%10+(2+(X 0+b 0)/10)%10)
    (eq1 : X 2=(X 1+0)%10+(X 1+b 1)%10)
    (eq2 : X 3=(X 2+0)%10+(8+(X 2+b 2)/10)%10)
    (eq3 : X 4=(X 3+1)%10+(X 3+b 3)%10)
    (eq4 : X 5=(X 4+1)%10+(14+(X 4+b 4)/10)%10)
    (eq5 : X 6=(X 5+1)%10+(X 5+b 5)%10)
    (eq6 : X 7=(X 6+0)%10+(2+(X 6+b 6)/10)%10)
    (carry3 : (X 3+b 3)/10=1) (carry5 : (X 5+b 5)/10=1) :
    (∀ i, i<8 → X i=sixValue 0 i) ∧ b 1=0 ∧ b 3=1 ∧ b 5=1 := by
  have xb0 := (bounds 0 (by decide)).1
  have xb2 := (bounds 2 (by decide)).1
  have xb3 := (bounds 3 (by decide)).1
  have xb4 := (bounds 4 (by decide)).1
  have xb5 := (bounds 5 (by decide)).1
  have xb6 := (bounds 6 (by decide)).1
  have bb0 := (bounds 0 (by decide)).2
  have bb1 := (bounds 1 (by decide)).2
  have bb2 := (bounds 2 (by decide)).2
  have bb3 := (bounds 3 (by decide)).2
  have bb4 := (bounds 4 (by decide)).2
  have bb5 := (bounds 5 (by decide)).2
  have bb6 := (bounds 6 (by decide)).2
  have options6 := (shifted_head_arithmetic 2 0 2 (X 6) (b 6)
    (by decide) (by intro a ha; omega) (by decide) xb6 bb6).mp
      (by simpa only [x7] using eq6.symm)
  have quotient4 : (X 4+b 4)/10≤1 := by omega
  have upper5 : X 5≤14 := by omega
  have late : X 5=10 ∧ b 5=1 ∧ X 6=2 := by
    rcases options6.1 with he|he|he <;> omega
  have options4 := (shifted_head_arithmetic 14 1 5 (X 4) (b 4)
    (by decide) (by intro a ha; omega) (by decide) xb4 bb4).mp
      (by simpa only [late.1] using eq4.symm)
  have x4options : X 4=14 ∨ X 4=5 := by
    rcases options4.1 with he|he|he <;> omega
  have middle :
      (X 3=16 ∧ X 4=14 ∧ b 3=1) ∨
      (X 3=12 ∧ X 4=5 ∧ b 3=0) := by
    rcases x4options with he|he <;> omega
  have x1 : X 1=4 := by omega
  have x2eq : X 2=8+b 1 := by omega
  have x2cases : X 2=8 ∨ X 2=9 := by omega
  have early : X 2=8 ∧ X 3=16 ∧ X 4=14 ∧ b 1=0 ∧ b 3=1 := by
    rcases x2cases with he|he
    · have x3 : X 3=16 := by omega
      rcases middle with hm|hm <;> omega
    · have x3lower : 17≤X 3 := by omega
      rcases middle with hm|hm <;> omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    have cases8 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
    rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · change X 0=2
      exact hroot
    · change X 1=4
      exact x1
    · change X 2=8
      exact early.1
    · change X 3=16
      exact early.2.1
    · change X 4=14
      exact early.2.2.1
    · change X 5=10
      exact late.1
    · change X 6=2
      exact late.2.2
    · change X 7=4
      exact x7
  · exact early.2.2.2.1
  · exact early.2.2.2.2
  · exact late.2.1

private theorem opening_guards_of_words
    (R : Nat → List Nat) (h : Right228 R 0)
    (X : Nat → Nat) (T : Nat → List Nat)
    (hword : ∀ i, i≤7 → R i=X i::T i) (hroot : X 0=2) :
    (∀ i, i<8 → X i=sixValue 0 i) ∧
    exitCarry (T 1).reverse (tableFrame 1).highIn=0 ∧
    exitCarry (T 3).reverse (tableFrame 3).highIn=1 ∧
    exitCarry (T 5).reverse (tableFrame 5).highIn=1 := by
  let b := fun i => exitCarry (T i).reverse (tableFrame (i%76)).highIn
  have bounds : ∀ i, i≤7 → X i≤18 ∧ b i≤1 := by
    intro i hi
    have cap := h i (by omega)
    rw [hword i hi] at cap
    have tailBound : bounded (T i).reverse := by
      intro a ha
      exact cap.1 a (by simp [List.mem_reverse.mp ha])
    have shape := table_shape (i%76) (Nat.mod_lt _ (by decide))
    exact ⟨cap.1 (X i) (by simp),
      exit_bound (T i).reverse (tableFrame (i%76)).highIn shape.highIn tailBound⟩
  have raw0 := opening_stationary_equations R h X T hword
    0 (by decide) true (by decide) (by decide)
  have raw1 := opening_stationary_equations R h X T hword
    1 (by decide) false (by decide) (by decide)
  have raw2 := opening_stationary_equations R h X T hword
    2 (by decide) true (by decide) (by decide)
  have raw3 := opening_stationary_equations R h X T hword
    3 (by decide) false (by decide) (by decide)
  have raw4 := opening_stationary_equations R h X T hword
    4 (by decide) true (by decide) (by decide)
  have raw5 := opening_stationary_equations R h X T hword
    5 (by decide) false (by decide) (by decide)
  have raw6 := opening_stationary_equations R h X T hword
    6 (by decide) true (by decide) (by decide)
  have eq0 := raw0.2
  have eq1 := raw1.2
  have eq2 := raw2.2
  have eq3 := raw3.2
  have eq4 := raw4.2
  have eq5 := raw5.2
  have eq6 := raw6.2
  have carry3 := raw3.1 rfl
  have carry5 := raw5.1 rfl
  change X 1=(X 0+0)%10+(2+(X 0+b 0)/10)%10 at eq0
  change X 2=(X 1+0)%10+(X 1+b 1)%10 at eq1
  change X 3=(X 2+0)%10+(8+(X 2+b 2)/10)%10 at eq2
  change X 4=(X 3+1)%10+(X 3+b 3)%10 at eq3
  change X 5=(X 4+1)%10+(14+(X 4+b 4)/10)%10 at eq4
  change X 6=(X 5+1)%10+(X 5+b 5)%10 at eq5
  change X 7=(X 6+0)%10+(2+(X 6+b 6)/10)%10 at eq6
  change (X 3+b 3)/10=1 at carry3
  change (X 5+b 5)/10=1 at carry5
  have cap7 := h 7 (by decide)
  rw [hword 7 (by decide),six_next228] at cap7
  have shape7 := table_shape (7%76) (by decide)
  have pin7 := accepted_right_head_pin (tableFrame (7%76))
    (sixValue 0 7) (sixCarry 0 7) (sixDigit 0 7)
    (X 7) (T 7) (R ((7+1)%228))
    (six_bound 0 7) (six_reset 0 7) rfl shape7.highIn
    (by decide) (by decide) cap7
  have x7 : X 7=4 := pin7.1
  have outcome := opening_arithmetic X b bounds hroot x7
    eq0 eq1 eq2 eq3 eq4 eq5 eq6 carry3 carry5
  refine ⟨outcome.1,?_,?_,?_⟩
  · simpa only [b] using outcome.2.1
  · simpa only [b] using outcome.2.2.1
  · simpa only [b] using outcome.2.2.2

/-- A root beginning with2 forces the first free heads at phases0 through7
to follow the uniform six-cycle. In particular, a root prefix2,2 satisfies
the premise. The actual low stationary carries at phases1,3,5 are forced
to0,1,1. The proof uses actual edges0 through7; the phase7 target is the
same R8 from the original full Right228 predicate.

AutomaticWidth supplies nonemptiness from the root. No additional width
premise, half-period row identification, or independently selected carry
is introduced. This is an opening-block theorem, not all-phase uniformity. -/
theorem right228_root_two_opening_guards
    (R : Nat → List Nat) (h : Right228 R 0)
    (A : List Nat) (hroot : R 0=2::A) :
    (∀ i, i<8 → (R i).headD 0=sixValue 0 i) ∧
    exitCarry (R 1).tail.reverse (tableFrame 1).highIn=0 ∧
    exitCarry (R 3).tail.reverse (tableFrame 3).highIn=1 ∧
    exitCarry (R 5).tail.reverse (tableFrame 5).highIn=1 := by
  have returning : N76UniformCapAccounting.ReturningRightCap 0 R := by
    intro t ht
    simpa only [N76UniformCapAccounting.rightCapStep,
      N76UniformCapAccounting.value_eq,N76UniformCapAccounting.carry_eq,
      N76UniformCapAccounting.digit_eq,Nat.mod_eq_of_lt ht,
      N76UniformCapAccounting.sixValue_mod228] using h t ht
  have width := N76UniformCapAccounting.returning_right_constant_width 0 R returning
  have words : ∀ i, i≤7 → R i=(R i).headD 0::(R i).tail := by
    intro i hi
    cases he : R i with
    | nil =>
      have wi := width i (by omega)
      rw [he,hroot] at wi
      simp only [List.length_nil,List.length_cons] at wi
      omega
    | cons a B => rfl
  exact opening_guards_of_words R h (fun i => (R i).headD 0)
    (fun i => (R i).tail) words (by change (R 0).headD 0=2; rw [hroot]; rfl)

#print axioms accepted_stationary_uniform_pair_head
#print axioms accepted_high_moving_uniform_pair_head
#print axioms accepted_moving_uniform_triple_head
#print axioms right228_low_guard_before_unshifted_move
#print axioms right228_root_two_opening_guards

end N76RightUniformHeadGuards
