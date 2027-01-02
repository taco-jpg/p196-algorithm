import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Exact six-column obstruction for a
four-clock digit return with three flat steps followed by one growth.
The graph is finite in the eight carry bits and the one delayed digit,
not in the cap width. No original definition is changed. -/
namespace P196.OriginalMotifScalarFourColumn
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 0

structure Cell where
  a : Nat
  b : Nat
  lo : Nat
  hi : Nat
  deriving DecidableEq

def cell (a b l h : Nat) : Cell :=
  ⟨(a+b+l)%10,(a+b+h)%10,(a+b+l)/10,(a+b+h)/10⟩

private structure Port where
  low : Nat
  high : Nat
  delayed : Nat
  deriving DecidableEq

private def pack (a b c d : Nat) : Nat := a+2*b+4*c+8*d
private def bit (n t : Nat) : Nat := n/2^t%2

private theorem pack_bits (a b c d : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1) (hd : d≤1) :
    bit (pack a b c d) 0=a ∧ bit (pack a b c d) 1=b ∧
    bit (pack a b c d) 2=c ∧ bit (pack a b c d) 3=d := by
  change (a+2*b+4*c+8*d)%2=a ∧
    ((a+2*b+4*c+8*d)/2)%2=b ∧
    ((a+2*b+4*c+8*d)/4)%2=c ∧
    ((a+2*b+4*c+8*d)/8)%2=d
  omega

private def advance (s : Port) (a h : Nat) : Option Port :=
  let c0 := cell a s.delayed (bit s.low 0) (bit h 0)
  let c1 := cell c0.a c0.b (bit s.low 1) (bit h 1)
  let c2 := cell c1.a c1.b (bit s.low 2) (bit h 2)
  let c3 := cell c2.a c2.b (bit s.low 3) (bit h 3)
  if c0.hi=bit s.high 0 ∧ c1.hi=bit s.high 1 ∧
     c2.hi=bit s.high 2 ∧ c3.hi=bit s.high 3 ∧ c3.a=a
  then some ⟨pack c0.lo c1.lo c2.lo c3.lo,h,c3.b⟩
  else none

private def certificate : List (Port × Nat) := [
  (⟨0,8,1⟩,0),
  (⟨8,2,0⟩,1),
  (⟨8,10,1⟩,1),
  (⟨2,1,4⟩,2),
  (⟨2,9,5⟩,2),
  (⟨10,3,4⟩,2),
  (⟨10,11,5⟩,2),
  (⟨1,1,6⟩,3),
  (⟨1,9,7⟩,3),
  (⟨9,3,6⟩,3),
  (⟨9,11,7⟩,3),
  (⟨1,7,3⟩,4),
  (⟨1,15,4⟩,4),
  (⟨1,0,4⟩,4),
  (⟨1,8,5⟩,4),
  (⟨9,2,4⟩,4),
  (⟨9,10,5⟩,4),
  (⟨3,1,8⟩,4),
  (⟨3,9,9⟩,4),
  (⟨11,3,8⟩,4),
  (⟨11,11,9⟩,4),
  (⟨10,13,0⟩,5),
  (⟨9,5,1⟩,5),
  (⟨9,13,2⟩,5),
  (⟨3,7,5⟩,5),
  (⟨3,15,6⟩,5),
  (⟨3,0,6⟩,5),
  (⟨3,8,7⟩,5),
  (⟨11,2,6⟩,5),
  (⟨11,10,7⟩,5)]

private def digits : List Nat := [0,1,2,3,4,5,6,7,8,9]
private def masks : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

private theorem digit_mem (a : Nat) (ha : a<10) : a∈digits := by
  simp [digits] <;> omega

private theorem mask_mem (h : Nat) (hh : h<16) : h∈masks := by
  simp [masks] <;> omega

private theorem certificate_closed :
    ∀ r ∈ certificate, ∀ a ∈ digits, ∀ h ∈ masks,
      ∀ v ∈ (advance r.1 a h).toList,
        (v,r.2+1) ∈ certificate := by decide

private theorem certificate_rank :
    ∀ r ∈ certificate, r.2≤5 := by decide

private theorem no_six_port_trace (s : Nat → Port)
    (hstart : s 0=⟨0,8,1⟩)
    (hstep : ∀ i, i<6 → ∃ a h : Nat, a∈digits ∧ h∈masks ∧
      advance (s i) a h=some (s (i+1))) : False := by
  have hr : ∀ i, i≤6 → (s i,i) ∈ certificate := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [hstart]
      decide
    | succ i ih =>
      intro hi
      obtain ⟨a,h,ha,hh,he⟩ := hstep i (by omega)
      have hc := certificate_closed (s i,i) (ih (by omega))
        a ha h hh (s (i+1))
      apply hc
      change s (i+1) ∈ (advance (s i) a h).toList
      rw [he]
      simp
  have hbad := certificate_rank (s 6,6) (hr 6 (by decide))
  omega

/-- Six physical outer columns suffice, irrespective of how many
of those columns belong to a cap versus a uniform middle.
A,B are the paired low/high digits, L,H the actual forward/backward
carries. The last high output is the NEXT outer-to-inner digit of
phase zero, because the fourth clock grows. The last low output
returns to the SAME digit. No guessed interior carry is imposed. -/
theorem physical_four_columns
    (A B L H : Nat → Nat → Nat)
    (ha : ∀ i, i<6 → A 0 i<10)
    (hl : ∀ t i, t<4 → i≤6 → L t i≤1)
    (hh : ∀ t i, t<4 → i≤6 → H t i≤1)
    (hl0 : ∀ t, t<4 → L t 0=0)
    (hh0 : H 0 0=0 ∧ H 1 0=0 ∧ H 2 0=0 ∧ H 3 0=1)
    (hb0 : B 0 0=1)
    (hf : ∀ t i, t<3 → i<6 →
      cell (A t i) (B t i) (L t i) (H t (i+1)) =
        ⟨A (t+1) i,B (t+1) i,L t (i+1),H t i⟩)
    (hg : ∀ i, i<6 →
      cell (A 3 i) (B 3 i) (L 3 i) (H 3 (i+1)) =
        ⟨A 0 i,B 0 (i+1),L 3 (i+1),H 3 i⟩) : False := by
  let s : Nat → Port := fun i =>
    ⟨pack (L 0 i) (L 1 i) (L 2 i) (L 3 i),
      pack (H 0 i) (H 1 i) (H 2 i) (H 3 i),B 0 i⟩
  have hs : s 0=⟨0,8,1⟩ := by
    dsimp only [s]
    rw [hl0 0 (by decide),hl0 1 (by decide),
      hl0 2 (by decide),hl0 3 (by decide),
      hh0.1,hh0.2.1,hh0.2.2.1,hh0.2.2.2,hb0] <;> rfl
  apply no_six_port_trace s hs
  intro i hi
  have il : i≤6 := by omega
  have inext : i+1≤6 := by omega
  have bl := pack_bits (L 0 i) (L 1 i) (L 2 i) (L 3 i)
    (hl 0 i (by decide) il) (hl 1 i (by decide) il)
    (hl 2 i (by decide) il) (hl 3 i (by decide) il)
  have bh := pack_bits (H 0 i) (H 1 i) (H 2 i) (H 3 i)
    (hh 0 i (by decide) il) (hh 1 i (by decide) il)
    (hh 2 i (by decide) il) (hh 3 i (by decide) il)
  have bn := pack_bits (H 0 (i+1)) (H 1 (i+1))
      (H 2 (i+1)) (H 3 (i+1))
    (hh 0 (i+1) (by decide) inext) (hh 1 (i+1) (by decide) inext)
    (hh 2 (i+1) (by decide) inext) (hh 3 (i+1) (by decide) inext)
  have hp : pack (H 0 (i+1)) (H 1 (i+1))
      (H 2 (i+1)) (H 3 (i+1))<16 := by
    unfold pack
    have h0 := hh 0 (i+1) (by decide) inext
    have h1 := hh 1 (i+1) (by decide) inext
    have h2 := hh 2 (i+1) (by decide) inext
    have h3 := hh 3 (i+1) (by decide) inext
    omega
  refine ⟨A 0 i,_,digit_mem _ (ha i hi),mask_mem _ hp,?_⟩
  change advance (s i) (A 0 i) (pack (H 0 (i+1)) (H 1 (i+1))
      (H 2 (i+1)) (H 3 (i+1)))=some (s (i+1))
  have f0 := hf 0 i (by decide) hi
  have f1 := hf 1 i (by decide) hi
  have f2 := hf 2 i (by decide) hi
  change cell (A 0 i) (B 0 i) (L 0 i) (H 0 (i+1)) =
    ⟨A 1 i,B 1 i,L 0 (i+1),H 0 i⟩ at f0
  change cell (A 1 i) (B 1 i) (L 1 i) (H 1 (i+1)) =
    ⟨A 2 i,B 2 i,L 1 (i+1),H 1 i⟩ at f1
  change cell (A 2 i) (B 2 i) (L 2 i) (H 2 (i+1)) =
    ⟨A 3 i,B 3 i,L 2 (i+1),H 2 i⟩ at f2
  simp only [advance,s]
  simp [bl.1,bl.2.1,bl.2.2.1,bl.2.2.2,
    bh.1,bh.2.1,bh.2.2.1,bh.2.2.2,
    bn.1,bn.2.1,bn.2.2.1,bn.2.2.2,f0,f1,f2,hg i hi]

#print axioms physical_four_columns
end P196.OriginalMotifScalarFourColumn
