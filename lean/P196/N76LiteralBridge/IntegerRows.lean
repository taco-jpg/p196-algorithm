import P196.N76LiteralBridge.CroppedStep

/-! Soundness of the exact integer normalization rows used by the frozen
literal228 model. Both full carry streams, the affine padding, both Boolean
gates, and the complete border equation are retained. This is a mathematical
row interface, not a formal semantics of Python, NumPy, SciPy, or a solver. -/
namespace N76LiteralBridge.IntegerRows

open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 8000000

def castWord (A : List Nat) : List Int := A.map (fun (a : Nat) => (a : Int))

/-- Each residual is exactly q+c-10*cNext, with the source carry included.
A complete width-n stream has n+1 carries; empty or truncated streams fail. -/
def CarryRows : List Nat → List Nat → Prop
  | [], [_] => True
  | q :: Q, c :: d :: C =>
      0 ≤ (q : Int) + (c : Int) - 10 * (d : Int) ∧
      (q : Int) + (c : Int) - 10 * (d : Int) ≤ 9 ∧
      CarryRows Q (d :: C)
  | _, _ => False

def residuals : List Nat → List Nat → List Int
  | q :: Q, c :: d :: C =>
      ((q : Int) + (c : Int) - 10 * (d : Int)) :: residuals Q (d :: C)
  | _, _ => []

/-- Integer digit bounds determine every actual carry and normalized digit.
No independent carry choice remains after this implication. -/
theorem carry_rows_sound (Q : List Nat) (c : Nat) (C : List Nat)
    (h : CarryRows Q (c :: C)) :
    c :: C = trace Q c ∧ residuals Q (c :: C) = castWord (digits Q c) := by
  induction Q generalizing c C with
  | nil =>
    cases C with
    | nil => exact ⟨rfl, rfl⟩
    | cons d C => simp [CarryRows] at h
  | cons q Q ih =>
    cases C with
    | nil => simp [CarryRows] at h
    | cons d C =>
      obtain ⟨h0, h9, ht⟩ := h
      have hd : (q + c) / 10 = d := by omega
      have hr : (q : Int) + (c : Int) - 10 * (d : Int) =
          (((q + c) % 10 : Nat) : Int) := by omega
      obtain ⟨hc, hh⟩ := ih d C ht
      constructor
      · change c :: d :: C = c :: trace Q ((q + c) / 10)
        rw [hd, hc]
      · change ((q : Int) + (c : Int) - 10 * (d : Int)) ::
          residuals Q (d :: C) =
          (((q + c) % 10 : Nat) : Int) ::
            castWord (digits Q ((q + c) / 10))
        rw [hd, hr, hh]

private theorem rows_empty_impossible (Q : List Nat)
    (h : CarryRows Q []) : False := by
  cases Q <;> simp [CarryRows] at h

/-- The frozen model's two conditional bounds on a binary exit carry. -/
def GateRows (b0 b1 : Bool) (c : Nat) : Prop :=
  (b0 = false → c = 1) ∧ (b1 = false → c = 0)

private theorem gate_rows_sound (b0 b1 : Bool) (c : Nat)
    (hc : c ≤ 1) (h : GateRows b0 b1 c) :
    (if c = 0 then b0 else b1) = true := by
  cases b0 <;> cases b1 <;> simp_all [GateRows] <;> omega

/-- The affine interpolation used by the original integer matrix. -/
def linearPadding (A B : List Nat) (c : Nat) : List Int :=
  List.zipWith (fun (a b : Nat) => (a : Int) + ((b : Int) - (a : Int)) * (c : Int)) A B

private theorem affine_cell (a b c : Nat) (hc : c ≤ 1) :
    (a : Int) + ((b : Int) - (a : Int)) * (c : Int) =
      ((if c = 0 then a else b : Nat) : Int) := by
  have hb : c = 0 ∨ c = 1 := by omega
  rcases hb with rfl | rfl <;> simp <;> omega

private theorem linear_padding_eq (A B : List Nat) (c : Nat)
    (hc : c ≤ 1) (hl : A.length = B.length) :
    linearPadding A B c = castWord (if c = 0 then A else B) := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => by_cases hz : c = 0 <;> simp [linearPadding, castWord, hz]
    | cons b B => simp at hl
  | cons a A ih =>
    cases B with
    | nil => simp at hl
    | cons b B =>
      have hlen : A.length = B.length := by simpa using hl
      change ((a : Int) + ((b : Int) - (a : Int)) * (c : Int)) ::
          linearPadding A B c = castWord (if c = 0 then a :: A else b :: B)
      rw [affine_cell a b c hc, ih B hlen]
      by_cases hz : c = 0 <;> simp [hz, castWord]

private theorem cast_zip_add (A B : List Nat) :
    castWord (List.zipWith (· + ·) A B) =
      List.zipWith (· + ·) (castWord A) (castWord B) := by
  induction A generalizing B with
  | nil => rfl
  | cons a A ih =>
    cases B with
    | nil => rfl
    | cons b B =>
      simpa only [castWord, List.map_cons, List.zipWith_cons_cons,
        Int.natCast_add] using
          congrArg (List.cons ((a : Int) + (b : Int))) (ih B)

private theorem cast_injective (A B : List Nat)
    (h : castWord A = castWord B) : A = B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons b B => simp [castWord] at h
  | cons a A ih =>
    cases B with
    | nil => simp [castWord] at h
    | cons b B =>
      have hh : (a : Int) = (b : Int) ∧ castWord A = castWord B := by
        simpa only [castWord, List.map_cons, List.cons.injEq] using h
      have hab : a = b := by omega
      subst b
      exact congrArg (List.cons a) (ih B hh.2)

def PaddingShape (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) : Prop :=
  f.lowHead0.length = f.lowHead1.length ∧
  f.highLeft0.length = f.highLeft1.length ∧
  f.highRight0.length = f.highRight1.length

def linearWindow (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (Q L H : List Nat) : List Int :=
  List.zipWith (· + ·)
    (residuals Q L ++ linearPadding f.lowHead0 f.lowHead1 (L.getLastD 0))
    (linearPadding f.highLeft0 f.highLeft1 (H.getLastD 0) ++
      ((residuals Q.reverse H).reverse ++
        linearPadding f.highRight0 f.highRight1 (L.getLastD 0)))

/-- Full mathematical integer rows for one original table frame.
High carries are listed in reverse-source normalization order. The target
word is shared by the complete border equation, including every column. -/
def LinearRows (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (Q Z : List Nat) : Prop :=
  bounded Q ∧ ∃ L H : List Nat,
    L.headD 0 = f.lowIn ∧ H.headD 0 = f.highIn ∧
    CarryRows Q L ∧ CarryRows Q.reverse H ∧
    (∀ c ∈ L, c ≤ 1) ∧ (∀ c ∈ H, c ≤ 1) ∧
    GateRows f.prefix0 f.prefix1 (H.getLastD 0) ∧
    GateRows f.suffix0 f.suffix1 (L.getLastD 0) ∧
    linearWindow f Q L H = castWord (f.targetLeft ++ Z ++ f.targetRight)

/-- The affine integer rows imply the original literal acceptance relation. -/
theorem linear_rows_accept (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame) (Q Z : List Nat)
    (hshape : PaddingShape f) (h : LinearRows f Q Z) : Accept f Q Z := by
  obtain ⟨hb, L, H, hlhead, hhhead, hlrows, hhrows, hlbits, hhbits,
    hp, hs, hw⟩ := h
  cases L with
  | nil => exact False.elim (rows_empty_impossible Q hlrows)
  | cons li L =>
    cases H with
    | nil => exact False.elim (rows_empty_impossible Q.reverse hhrows)
    | cons hi H =>
      change li = f.lowIn at hlhead
      change hi = f.highIn at hhhead
      subst li
      subst hi
      have low := carry_rows_sound Q f.lowIn L hlrows
      have high := carry_rows_sound Q.reverse f.highIn H hhrows
      have elo : (f.lowIn :: L).getLastD 0 = exitCarry Q f.lowIn := by
        rw [low.1]
        exact traceExit_eq Q f.lowIn
      have ehi : (f.highIn :: H).getLastD 0 = exitCarry Q.reverse f.highIn := by
        rw [high.1]
        exact traceExit_eq Q.reverse f.highIn
      have loBound : exitCarry Q f.lowIn ≤ 1 :=
        exit_bound Q f.lowIn (hlbits _ (by simp)) hb
      have hiBound : exitCarry Q.reverse f.highIn ≤ 1 :=
        exit_bound Q.reverse f.highIn (hhbits _ (by simp))
          (fun a ha => hb a (List.mem_reverse.mp ha))
      have hwindow : linearWindow f Q (f.lowIn :: L) (f.highIn :: H) =
          castWord (frameWindow f Q) := by
        unfold linearWindow frameWindow window
        rw [low.2, high.2, elo, ehi]
        rw [linear_padding_eq _ _ _ loBound hshape.1,
          linear_padding_eq _ _ _ hiBound hshape.2.1,
          linear_padding_eq _ _ _ loBound hshape.2.2]
        rw [cast_zip_add]
        simp only [castWord, List.map_append, List.map_reverse]
      have hp' : (if exitCarry Q.reverse f.highIn = 0
          then f.prefix0 else f.prefix1) = true := by
        rw [ehi] at hp
        exact gate_rows_sound _ _ _ hiBound hp
      have hs' : (if exitCarry Q f.lowIn = 0
          then f.suffix0 else f.suffix1) = true := by
        rw [elo] at hs
        exact gate_rows_sound _ _ _ loBound hs
      exact ⟨hb, hp', cast_injective _ _ (hwindow.symm.trans hw), hs'⟩

private theorem table_padding_shape (t : Nat) (ht : t < 76) :
    PaddingShape (tableFrame t) := by
  have hall : ∀ i : Fin 76, PaddingShape (tableFrame i.val) := by
    unfold PaddingShape
    decide
  exact hall ⟨t, ht⟩

/-- Exactly228 shared successor rows, with the actual227-to-0 edge. -/
def IntegerRows228 (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 228 → LinearRows (tableFrame (t % 76))
    (Q (t % 228)) (Q ((t + 1) % 228))

theorem integer_rows228_original (Q : Nat → List Nat)
    (h : IntegerRows228 Q) : N228Construction.First228 Q := by
  apply (literal_first228_iff_original Q).mp
  intro t ht
  exact linear_rows_accept _ _ _
    (table_padding_shape (t % 76) (Nat.mod_lt _ (by decide))) (h t ht)

#print axioms carry_rows_sound
#print axioms linear_rows_accept
#print axioms integer_rows228_original

end N76LiteralBridge.IntegerRows
