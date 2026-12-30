import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

/-!
Actual outgoing-carry cuts for the exact First228 seam target.
The general carry/mass telescope is pre-existing mathematics, published in
CarryCountDecoding.weightedCount_balance and MovingCorridorFlux.trace_accounting.
Those endpoints concern ordinary or corridor orbits. This module specializes
the accounting to the two actual normalizations in the existing literal seam
interface. It supplies no accepted stream or temporal-return witness.
-/
namespace N76LiteralBridge.CarryCountCuts
open N152CarrySeparation
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev LiteralFrame := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame

/-- Count every outgoing carry, including the terminal carry, in the actual
left-to-right normalization. The initial inlet itself is not counted. -/
def outgoingCount : List Nat → Nat → Nat
  | [], _ => 0
  | a::A, c => (a+c)/10 + outgoingCount A ((a+c)/10)

theorem outgoingCount_trace (Q : List Nat) (c : Nat) :
    (trace Q c).sum = c + outgoingCount Q c := by
  induction Q generalizing c with
  | nil => simp [trace,outgoingCount]
  | cons a A ih => simp only [trace,List.sum_cons,outgoingCount,ih]

/-- Exact decimal normalization accounting, retaining both boundary carries. -/
theorem normalization_balance (Q : List Nat) (c : Nat) :
    (digits Q c).sum + 9*outgoingCount Q c + exitCarry Q c = Q.sum+c := by
  induction Q generalizing c with
  | nil => simp [digits,outgoingCount,exitCarry]
  | cons a A ih =>
    have hh := ih ((a+c)/10)
    simp only [digits,outgoingCount,exitCarry,List.sum_cons]
    omega

private theorem nat_sum_append (A B : List Nat) : (A++B).sum=A.sum+B.sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp [List.sum_cons,ih,Nat.add_assoc]

private theorem nat_sum_reverse (A : List Nat) : A.reverse.sum=A.sum := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [List.reverse_cons,nat_sum_append,List.sum_cons,List.sum_nil,ih,Nat.add_zero]
    omega

private theorem zip_sum (A B : List Nat) (hlen : A.length=B.length) :
    (List.zipWith (·+·) A B).sum=A.sum+B.sum := by
  induction A generalizing B with
  | nil =>
    have hb : B=[] := List.length_eq_zero_iff.mp hlen.symm
    subst B
    rfl
  | cons a A ih =>
    cases B with
    | nil => simp at hlen
    | cons b B =>
      have hl : A.length=B.length := by simpa using hlen
      simp only [List.zipWith_cons_cons,List.sum_cons,ih B hl]
      omega

private def lowPad (f : LiteralFrame) (l : Nat) : List Nat :=
  if l=0 then f.lowHead0 else f.lowHead1
private def highPad (f : LiteralFrame) (h : Nat) : List Nat :=
  if h=0 then f.highLeft0 else f.highLeft1
private def rightPad (f : LiteralFrame) (l : Nat) : List Nat :=
  if l=0 then f.highRight0 else f.highRight1
private def lowGuard (f : LiteralFrame) (l : Nat) : Bool :=
  if l=0 then f.suffix0 else f.suffix1
private def highGuard (f : LiteralFrame) (h : Nat) : Bool :=
  if h=0 then f.prefix0 else f.prefix1

private def frameOffset (f : LiteralFrame) (l h : Nat) : Int :=
  (f.lowIn:Int)+(f.highIn:Int)-(l:Int)-(h:Int)+
  ((lowPad f l).sum:Int)+((highPad f h).sum:Int)+
  ((rightPad f l).sum:Int)-(f.targetLeft.sum:Int)-(f.targetRight.sum:Int)

private def MassFields (f : LiteralFrame) (k : Int) : Prop :=
  f.lowIn≤1 ∧ f.highIn≤1 ∧ ∀ l h : Fin 2,
    (lowPad f l).length=(highPad f h).length+(rightPad f l).length ∧
    (lowGuard f l=true → highGuard f h=true → frameOffset f l h=k)

private instance (f : LiteralFrame) (k : Int) : Decidable (MassFields f k) := by
  unfold MassFields
  infer_instance

/-- Exact integer offsets of the already verified76 literal frames. The
guarded value is independent of both actual exit bits. -/
def offsets : List Int :=
  [0,0,3,0,0,1,-3,-7,7,0,2,0,1,0,6,6,2,1,2,0,-4,0,-5,1,-3,0,-2,1,
   6,-1,1,0,3,-1,-2,0,2,-12,4,-1,7,0,4,0,1,-6,6,0,-2,1,0,0,2,-8,
   8,0,4,0,2,-1,2,-1,-2,1,2,-1,7,0,-6,0,5,-1,5,0,4,-8]

private theorem all_table_fields : ∀ t : Fin 76,
    MassFields (tableFrame t) (offsets.getD t 0) := by decide

private theorem frame_balance (f : LiteralFrame) (k : Int) (hf : MassFields f k)
    (Q Z : List Nat) (h : Accept f Q Z) :
    (Z.sum:Int)+9*((outgoingCount Q f.lowIn:Int)+
      (outgoingCount Q.reverse f.highIn:Int)) = 2*(Q.sum:Int)+k := by
  let l := exitCarry Q f.lowIn
  let r := exitCarry Q.reverse f.highIn
  have hl : l≤1 := exit_bound Q f.lowIn hf.1 h.1
  have hr : r≤1 := exit_bound Q.reverse f.highIn hf.2.1
    (by simpa [bounded] using h.1)
  have hh := hf.2.2 ⟨l,by omega⟩ ⟨r,by omega⟩
  have hgL : lowGuard f l=true := h.2.2.2
  have hgH : highGuard f r=true := h.2.1
  have hk : frameOffset f l r=k := hh.2 hgL hgH
  have hlen : (digits Q f.lowIn++lowPad f l).length =
      (highPad f r++((digits Q.reverse f.highIn).reverse++rightPad f l)).length := by
    simp only [List.length_append,List.length_reverse,digits_length]
    have ht := hh.1
    simp only [Fin.val_mk] at ht
    omega
  have hs := congrArg List.sum h.2.2.1
  change (List.zipWith (·+·) (digits Q f.lowIn++lowPad f l)
    (highPad f r++((digits Q.reverse f.highIn).reverse++rightPad f l))).sum =
    (f.targetLeft++Z++f.targetRight).sum at hs
  rw [zip_sum _ _ hlen] at hs
  simp only [nat_sum_append,nat_sum_reverse] at hs
  have hlow := normalization_balance Q f.lowIn
  have hhigh := normalization_balance Q.reverse f.highIn
  simp only [nat_sum_reverse] at hhigh
  change (digits Q f.lowIn).sum+9*outgoingCount Q f.lowIn+l=Q.sum+f.lowIn at hlow
  change (digits Q.reverse f.highIn).sum+9*outgoingCount Q.reverse f.highIn+r=Q.sum+f.highIn at hhigh
  unfold frameOffset at hk
  omega

def phaseOffset (t : Nat) : Int := offsets.getD (t%76) 0
def phaseMass (Q : Nat → List Nat) (t : Nat) : Int := (Q (t%228)).sum
def phaseCount (Q : Nat → List Nat) (t : Nat) : Int :=
  (outgoingCount (Q (t%228)) (tableFrame (t%76)).lowIn:Int)+
  (outgoingCount (Q (t%228)).reverse (tableFrame (t%76)).highIn:Int)

/-- Complete original acceptance supplies the exact mass law with actual
normalizations. No independent recurrence or carry field is assumed. -/
theorem first228_exact_mass (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (t : Nat) (ht : t<228) :
    phaseMass Q (t+1)+9*phaseCount Q t=2*phaseMass Q t+phaseOffset t := by
  have ha := ((literal_first228_iff_original Q).mpr h) t ht
  exact frame_balance (tableFrame (t%76)) (phaseOffset t)
    (all_table_fields ⟨t%76,Nat.mod_lt _ (by decide)⟩) _ _ ha

def block5 (f : Nat → Int) (n : Nat) : Int :=
  3*f (4*n)+4*f (4*n+1)+2*f (4*n+2)+f (4*n+3)
def weighted5 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => weighted5 f n+block5 f n

def block7 (f : Nat → Int) (n : Nat) : Int :=
  4*f (3*n)+2*f (3*n+1)+f (3*n+2)
def weighted7 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => weighted7 f n+block7 f n

def block13 (f : Nat → Int) (n : Nat) : Int :=
  7*f (12*n)+10*f (12*n+1)+5*f (12*n+2)+9*f (12*n+3)+
  11*f (12*n+4)+12*f (12*n+5)+6*f (12*n+6)+3*f (12*n+7)+
  8*f (12*n+8)+4*f (12*n+9)+2*f (12*n+10)+f (12*n+11)
def weighted13 (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => weighted13 f n+block13 f n

private theorem accumulated5 (M C K : Nat → Int) (n : Nat)
    (h : ∀ t, t<4*n → M (t+1)+9*C t=2*M t+K t) :
    (M (4*n)+9*weighted5 C n-weighted5 K n)%5=M 0%5 := by
  induction n with
  | zero => simp [weighted5]
  | succ n ih =>
    have hi := ih (fun t ht => h t (by omega))
    have h0 : M (4*n+1)+9*C (4*n)=2*M (4*n)+K (4*n) := by
      simpa [Nat.add_assoc] using h (4*n) (by omega)
    have h1 : M (4*n+2)+9*C (4*n+1)=2*M (4*n+1)+K (4*n+1) := by
      simpa [Nat.add_assoc] using h (4*n+1) (by omega)
    have h2 : M (4*n+3)+9*C (4*n+2)=2*M (4*n+2)+K (4*n+2) := by
      simpa [Nat.add_assoc] using h (4*n+2) (by omega)
    have h3 : M (4*n+4)+9*C (4*n+3)=2*M (4*n+3)+K (4*n+3) := by
      simpa [Nat.add_assoc] using h (4*n+3) (by omega)
    have hb : M (4*n+4)+9*block5 C n=6*M (4*n)+5*M (4*n+1)+block5 K n := by
      unfold block5
      omega
    rw [show 4*(n+1)=4*n+4 by omega]
    simp only [weighted5]
    omega

private theorem accumulated7 (M C K : Nat → Int) (n : Nat)
    (h : ∀ t, t<3*n → M (t+1)+9*C t=2*M t+K t) :
    (M (3*n)+9*weighted7 C n-weighted7 K n)%7=M 0%7 := by
  induction n with
  | zero => simp [weighted7]
  | succ n ih =>
    have hi := ih (fun t ht => h t (by omega))
    have h0 : M (3*n+1)+9*C (3*n)=2*M (3*n)+K (3*n) := by
      simpa [Nat.add_assoc] using h (3*n) (by omega)
    have h1 : M (3*n+2)+9*C (3*n+1)=2*M (3*n+1)+K (3*n+1) := by
      simpa [Nat.add_assoc] using h (3*n+1) (by omega)
    have h2 : M (3*n+3)+9*C (3*n+2)=2*M (3*n+2)+K (3*n+2) := by
      simpa [Nat.add_assoc] using h (3*n+2) (by omega)
    have hb : M (3*n+3)+9*block7 C n=8*M (3*n)+block7 K n := by
      unfold block7
      omega
    rw [show 3*(n+1)=3*n+3 by omega]
    simp only [weighted7]
    omega

private theorem accumulated13 (M C K : Nat → Int) (n : Nat)
    (h : ∀ t, t<12*n → M (t+1)+9*C t=2*M t+K t) :
    (M (12*n)+9*weighted13 C n-weighted13 K n)%13=M 0%13 := by
  induction n with
  | zero => simp [weighted13]
  | succ n ih =>
    have hi := ih (fun t ht => h t (by omega))
    have h0 : M (12*n+1)+9*C (12*n)=2*M (12*n)+K (12*n) := by
      simpa [Nat.add_assoc] using h (12*n) (by omega)
    have h1 : M (12*n+2)+9*C (12*n+1)=2*M (12*n+1)+K (12*n+1) := by
      simpa [Nat.add_assoc] using h (12*n+1) (by omega)
    have h2 : M (12*n+3)+9*C (12*n+2)=2*M (12*n+2)+K (12*n+2) := by
      simpa [Nat.add_assoc] using h (12*n+2) (by omega)
    have h3 : M (12*n+4)+9*C (12*n+3)=2*M (12*n+3)+K (12*n+3) := by
      simpa [Nat.add_assoc] using h (12*n+3) (by omega)
    have h4 : M (12*n+5)+9*C (12*n+4)=2*M (12*n+4)+K (12*n+4) := by
      simpa [Nat.add_assoc] using h (12*n+4) (by omega)
    have h5 : M (12*n+6)+9*C (12*n+5)=2*M (12*n+5)+K (12*n+5) := by
      simpa [Nat.add_assoc] using h (12*n+5) (by omega)
    have h6 : M (12*n+7)+9*C (12*n+6)=2*M (12*n+6)+K (12*n+6) := by
      simpa [Nat.add_assoc] using h (12*n+6) (by omega)
    have h7 : M (12*n+8)+9*C (12*n+7)=2*M (12*n+7)+K (12*n+7) := by
      simpa [Nat.add_assoc] using h (12*n+7) (by omega)
    have h8 : M (12*n+9)+9*C (12*n+8)=2*M (12*n+8)+K (12*n+8) := by
      simpa [Nat.add_assoc] using h (12*n+8) (by omega)
    have h9 : M (12*n+10)+9*C (12*n+9)=2*M (12*n+9)+K (12*n+9) := by
      simpa [Nat.add_assoc] using h (12*n+9) (by omega)
    have h10 : M (12*n+11)+9*C (12*n+10)=2*M (12*n+10)+K (12*n+10) := by
      simpa [Nat.add_assoc] using h (12*n+10) (by omega)
    have h11 : M (12*n+12)+9*C (12*n+11)=2*M (12*n+11)+K (12*n+11) := by
      simpa [Nat.add_assoc] using h (12*n+11) (by omega)
    have hb : M (12*n+12)+9*block13 C n=14*M (12*n)+
        13*(M (12*n+1)+M (12*n+3)+M (12*n+4)+M (12*n+5)+M (12*n+8))+block13 K n := by
      unfold block13
      omega
    rw [show 12*(n+1)=12*n+12 by omega]
    simp only [weighted13]
    omega

theorem offset_weight5 : weighted5 phaseOffset 57=150 := by decide
theorem offset_weight7 : weighted7 phaseOffset 76=231 := by decide
theorem offset_weight13 : weighted13 phaseOffset 19=455 := by decide

/-- Period4 weights3,4,2,1 on all228 actual two-stream outgoing counts. -/
theorem first228_carry_mod5 (Q : Nat → List Nat) (h : N228Construction.First228 Q) :
    weighted5 (phaseCount Q) 57%5=0 := by
  have hh := accumulated5 (phaseMass Q) (phaseCount Q) phaseOffset 57
    (fun t ht => first228_exact_mass Q h t (by omega))
  rw [offset_weight5] at hh
  change (phaseMass Q 0+9*weighted5 (phaseCount Q) 57-150)%5=phaseMass Q 0%5 at hh
  omega

/-- Period3 weights4,2,1; the actual three-lap return remains literal. -/
theorem first228_carry_mod7 (Q : Nat → List Nat) (h : N228Construction.First228 Q) :
    weighted7 (phaseCount Q) 76%7=0 := by
  have hh := accumulated7 (phaseMass Q) (phaseCount Q) phaseOffset 76
    (fun t ht => first228_exact_mass Q h t (by omega))
  rw [offset_weight7] at hh
  change (phaseMass Q 0+9*weighted7 (phaseCount Q) 76-231)%7=phaseMass Q 0%7 at hh
  omega

/-- Period12 weights7,10,5,9,11,12,6,3,8,4,2,1, all at most12. -/
theorem first228_carry_mod13 (Q : Nat → List Nat) (h : N228Construction.First228 Q) :
    weighted13 (phaseCount Q) 19%13=0 := by
  have hh := accumulated13 (phaseMass Q) (phaseCount Q) phaseOffset 19
    (fun t ht => first228_exact_mass Q h t (by omega))
  rw [offset_weight13] at hh
  change (phaseMass Q 0+9*weighted13 (phaseCount Q) 19-455)%13=phaseMass Q 0%13 at hh
  omega

#print axioms outgoingCount_trace
#print axioms normalization_balance
#print axioms first228_exact_mass
#print axioms offset_weight5
#print axioms offset_weight7
#print axioms offset_weight13
#print axioms first228_carry_mod5
#print axioms first228_carry_mod7
#print axioms first228_carry_mod13
end N76LiteralBridge.CarryCountCuts
