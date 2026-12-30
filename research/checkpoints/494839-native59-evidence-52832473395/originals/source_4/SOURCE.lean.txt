import P196.W20ScalarT240.Terminal5TenSixLowFifthAlgebra
import P196.W20ScalarT240.Terminal5TenSixFutureActual

namespace W20ScalarT240.Terminal5TenSixLowFifth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (h : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have same : (q.take n).getD i 0=q.getD i 0 := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]
  exact same.symm.trans (congrArg (fun r : List Nat => r.getD i 0) h)

private theorem extend_four (q : List Nat) (a b c d : Nat)
    (hp : q.take 4=[a,b,c,d]) (hl : 5≤q.length) :
    q.take 5=[a,b,c,d,q.getD 4 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z zs =>
        cases zs with
        | nil => simp at hl
        | cons w ws =>
          cases ws with
          | nil => simp at hl
          | cons t ts => simp_all

structure Good11Profile (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (r : Fin 19) (a11 b12 c13 d14 : Fin 2) : Prop where
  value : r.val=(Q rows base 11).getD 4 0
  acut : a11.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 5
  bcut : b12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 5
  ccut : c13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 4
  dcut : d14.val=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 4
  q11 : (Q rows base 11).take 5=
    [1,7,5,Terminal11ZeroFiveFifth.offset j,r.val]
  cut11_four : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 4=
    (if j.val=1 then 1 else 0)
  cut13_three : highCarryAt (Q rows base 13) (scalarCarry (base+13)) 3=0
  source_case : Terminal11ZeroFiveFifthClosed.SourceCase
    1 j.val r.val a11.val ((Q rows base 12).take 5)
  q13 : (Q rows base 13).take 4=[8,6,6,8]
  q14 : (Q rows base 14).take 4=[17,12,12,16+c13.val]
  q15 : (Q rows base 15).take 4=[8,11,6,10+c13.val]
  cut14_three : highCarryAt (Q rows base 14) (scalarCarry (base+14)) 3=1

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base y : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f : Fin 2) : Prop where
  prior : Terminal5TenSixFuture.FutureProfile width rows base 5
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
  low_arm : A7.val=0
  source_value : y=(Q rows base 5).getD 4 0
  entry : (Q rows base 5).take 5=[7,10,6,5,y]
  acut : a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5
  bcut : b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 5
  ccut : c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 5
  dcut : d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5
  ecut : e.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 4
  fcut : f.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4
  link6 : (u6 y a.val+b.val)/10=A6.val
  link8 : (w8 (v7 (u6 y a.val) b.val) c.val+d.val)/10=A8.val
  link10 : (t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val+f.val)/10=A10.val
  gate5 : (y+a.val)/10=0
  gate7 : (v7 (u6 y a.val) b.val+c.val)/10=0
  gate9 : (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val+e.val)/10=1
  q6 : (Q rows base 6).take 5=[15,0,13,10,u6 y a.val]
  q7 : (Q rows base 7).take 5=[10,6,4,5,v7 (u6 y a.val) b.val]
  q8 : (Q rows base 8).take 5=[1,13,8,10,w8 (v7 (u6 y a.val) b.val) c.val]
  q9 : (Q rows base 9).take 4=[5,12,9,z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val]
  q10 : (Q rows base 10).take 4=[11,5,0,t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val]
  q11 : (Q rows base 11).take 4=[1,7,5,2]
  source_port : SourcePort y a.val
  source_correlations : (y=4 → A6.val=0) ∧ (y=8 → A6.val=1)
  selected_cuts : c.val=0 ∧ e.val=1 ∧ A8.val=1 ∧ A10.val=0
  selected_rows : v7 (u6 y a.val) b.val=9 ∧
    w8 (v7 (u6 y a.val) b.val) c.val=18 ∧
    z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val=10 ∧
    t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val=2
  good11 : ∃ j : Fin 3, ∃ r : Fin 19, ∃ a11 b12 c13 d14 : Fin 2,
    Good11Profile rows base j r a11 b12 c13 d14 ∧ j.val=1 ∧
    ((r.val=11 ∧ a11.val=1) ∨ (r.val=16 ∧ a11.val=0))

theorem profile_low_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2)
    (old : Terminal5TenSixFuture.FutureProfile width rows base 5
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10)
    (low : A7.val=0) :
    ∃ a b c d e f : Fin 2,
      ActualProfile width rows base ((Q rows base 5).getD 4 0)
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f := by
  let y := (Q rows base 5).getD 4 0
  have hw5 : 5≤width := old.width_five
  have hw4 : 4≤width := by omega
  have selectedOld := Terminal5TenSixFuture.port_values 5 A5.val A7.val A9.val old.selected
  have old5 : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4=0 :=
    old.prior.A5cut.symm.trans selectedOld.1
  have old7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4=0 :=
    old.prior.A7cut.symm.trans low
  have old9 : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3=1 :=
    old.prior.A9cut.symm.trans ((selectedOld.2.1 low).2)
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  have entry : (Q rows base 5).take 5=[7,10,6,5,y] :=
    extend_four _ 7 10 6 5 old.prior.entry (by omega)
  obtain ⟨a,acut,out5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 5 (by decide) hw5 5 (by decide)
  change a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5 at acut
  change (Q rows base 6).take 5=(step 5 ((Q rows base 5).take 5) a.val).take 5 at out5
  have ab : a.val≤1 := Nat.le_of_lt_succ a.isLt
  have rec5 := highCarryAt_eq (Q rows base 5) (scalarCarry (base+5)) 4
    (by rw [len5]; omega)
  change highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4=
    ((Q rows base 5).getD 4 0+highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5)/10 at rec5
  rw [old5,take_value _ _ 5 4 (by decide) entry,←acut] at rec5
  have gate5 : (y+a.val)/10=0 := rec5.symm
  have ub : u6 y a.val≤18 := by unfold u6; omega
  have q6 : (Q rows base 6).take 5=[15,0,13,10,u6 y a.val] := by
    simpa only [entry,image5 y a.val gate5] using out5
  obtain ⟨b,bcut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 5 (by decide) hw5 5 (by decide)
  change b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 5 at bcut
  change (Q rows base 7).take 5=(step 6 ((Q rows base 6).take 5) b.val).take 5 at out6
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q7 : (Q rows base 7).take 5=[10,6,4,5,v7 (u6 y a.val) b.val] := by
    simpa only [q6,image6 _ b.val ub bb] using out6
  have len6 : (Q rows base 6).length=width :=
    (caps_head_data width rows hc (base+6) (by omega)).source_length
  have rec6 := highCarryAt_eq (Q rows base 6) (scalarCarry (base+6)) 4
    (by rw [len6]; omega)
  change highCarryAt (Q rows base 6) (scalarCarry (base+6)) 4=
    ((Q rows base 6).getD 4 0+highCarryAt (Q rows base 6) (scalarCarry (base+6)) 5)/10 at rec6
  rw [take_value _ _ 5 4 (by decide) q6,←bcut,←old.prior.A6cut] at rec6
  have link6 : (u6 y a.val+b.val)/10=A6.val := rec6.symm
  obtain ⟨c,ccut,out7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 5 (by decide) hw5 5 (by decide)
  change c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 5 at ccut
  change (Q rows base 8).take 5=(step 7 ((Q rows base 7).take 5) c.val).take 5 at out7
  have cb : c.val≤1 := Nat.le_of_lt_succ c.isLt
  have len7 : (Q rows base 7).length=width :=
    (caps_head_data width rows hc (base+7) (by omega)).source_length
  have rec7 := highCarryAt_eq (Q rows base 7) (scalarCarry (base+7)) 4
    (by rw [len7]; omega)
  change highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4=
    ((Q rows base 7).getD 4 0+highCarryAt (Q rows base 7) (scalarCarry (base+7)) 5)/10 at rec7
  rw [old7,take_value _ _ 5 4 (by decide) q7,←ccut] at rec7
  have gate7 : (v7 (u6 y a.val) b.val+c.val)/10=0 := rec7.symm
  have vb : v7 (u6 y a.val) b.val≤9 := by omega
  have wb : w8 (v7 (u6 y a.val) b.val) c.val≤18 := by unfold w8; omega
  have q8 : (Q rows base 8).take 5=[1,13,8,10,w8 (v7 (u6 y a.val) b.val) c.val] := by
    simpa only [q7,image7 _ c.val gate7] using out7
  obtain ⟨d,dcut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 5 (by decide) hw5 4 (by decide)
  change d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5 at dcut
  change (Q rows base 9).take 4=(step 8 ((Q rows base 8).take 5) d.val).take 4 at out8
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q9 : (Q rows base 9).take 4=[5,12,9,z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val] := by
    simpa only [q8,image8 _ d.val wb db] using out8
  have len8 : (Q rows base 8).length=width :=
    (caps_head_data width rows hc (base+8) (by omega)).source_length
  have rec8 := highCarryAt_eq (Q rows base 8) (scalarCarry (base+8)) 4
    (by rw [len8]; omega)
  change highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4=
    ((Q rows base 8).getD 4 0+highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5)/10 at rec8
  rw [take_value _ _ 5 4 (by decide) q8,←dcut,←old.prior.A8cut] at rec8
  have link8 : (w8 (v7 (u6 y a.val) b.val) c.val+d.val)/10=A8.val := rec8.symm
  obtain ⟨e,ecut,out9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 4 (by decide) hw4 4 (by decide)
  change e.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 4 at ecut
  change (Q rows base 10).take 4=(step 9 ((Q rows base 9).take 4) e.val).take 4 at out9
  have eb : e.val≤1 := Nat.le_of_lt_succ e.isLt
  have len9 : (Q rows base 9).length=width :=
    (caps_head_data width rows hc (base+9) (by omega)).source_length
  have rec9 := highCarryAt_eq (Q rows base 9) (scalarCarry (base+9)) 3
    (by rw [len9]; omega)
  change highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3=
    ((Q rows base 9).getD 3 0+highCarryAt (Q rows base 9) (scalarCarry (base+9)) 4)/10 at rec9
  rw [old9,take_value _ _ 4 3 (by decide) q9,←ecut] at rec9
  have gate9 : (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val+e.val)/10=1 := rec9.symm
  have allBounds := bounds y a.val b.val c.val d.val e.val ab bb cb db eb gate5 gate7 gate9
  have tb : t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val≤2 :=
    allBounds.2.2.2.2
  have q10 : (Q rows base 10).take 4=[11,5,0,t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val] := by
    simpa only [q9,image9 _ e.val gate9] using out9
  obtain ⟨f,fcut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 4 (by decide) hw4 4 (by decide)
  change f.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4 at fcut
  change (Q rows base 11).take 4=(step 10 ((Q rows base 10).take 4) f.val).take 4 at out10
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have q11raw : (Q rows base 11).take 4=[1,7,5,t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val] := by
    simpa only [q10,image10 _ f.val tb fb] using out10
  have len10 : (Q rows base 10).length=width :=
    (caps_head_data width rows hc (base+10) (by omega)).source_length
  have rec10 := highCarryAt_eq (Q rows base 10) (scalarCarry (base+10)) 3
    (by rw [len10]; omega)
  change highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3=
    ((Q rows base 10).getD 3 0+highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4)/10 at rec10
  rw [take_value _ _ 4 3 (by decide) q10,←fcut,←old.prior.A10cut] at rec10
  have link10 : (t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val+f.val)/10=A10.val := rec10.symm
  obtain ⟨j,r,a11,b12,c13,d14,rv,ca,cb12,cc13,cd14,gq11,gcut11,gcut13,gsource,gq13,gq14,gq15,gcut14⟩ :=
    Terminal11ZeroFiveFifthClosed.caps_phase11_zero_five_good_profile
      width rows hc base hb hw5 (⟨1,by decide⟩ : Fin 2) (old.five_row low)
  have good : Good11Profile rows base j r a11 b12 c13 d14 := by
    refine ⟨rv,ca,cb12,cc13,cd14,?_,gcut11,gcut13,gsource,gq13,gq14,gq15,gcut14⟩
    simpa only [Nat.mul_one,Nat.sub_self,Nat.mul_zero,Nat.zero_add] using gq11
  have actualFourth := take_value _ _ 4 3 (by decide) q11raw
  have goodFourth := take_value _ _ 5 3 (by decide) good.q11
  have join : t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val=
      Terminal11ZeroFiveFifth.offset j := actualFourth.symm.trans goodFourth
  have js : j.val=1 ∨ j.val=2 := by
    have h := good.source_case
    unfold Terminal11ZeroFiveFifthClosed.SourceCase at h
    omega
  have j1 : j.val=1 := by
    rcases js with h1 | h2
    · exact h1
    · have offset7 : Terminal11ZeroFiveFifth.offset j=7 := by
        unfold Terminal11ZeroFiveFifth.offset
        rw [h2]
        rfl
      rw [offset7] at join
      omega
  have offset2 : Terminal11ZeroFiveFifth.offset j=2 := by
    unfold Terminal11ZeroFiveFifth.offset
    rw [j1]
    rfl
  have terminal : t10 (z9 (w8 (v7 (u6 y a.val) b.val) c.val) d.val) e.val=2 :=
    join.trans offset2
  have picked := selected y a.val b.val c.val d.val e.val f.val
    ab bb cb db eb fb gate5 gate7 gate9 terminal
  obtain ⟨source,c0,e1,v9,w18,z10,quot8,quot10⟩ := picked
  have correlations : (y=4 → A6.val=0) ∧ (y=8 → A6.val=1) := by
    constructor
    · intro yy
      have a0 : a.val=0 := by
        have h := source
        unfold SourcePort at h
        omega
      have h := link6
      simp only [u6,yy,a0] at h
      omega
    · intro yy
      have a1 : a.val=1 := by
        have h := source
        unfold SourcePort at h
        omega
      have h := link6
      simp only [u6,yy,a1] at h
      omega
  have goodPort : (r.val=11 ∧ a11.val=1) ∨ (r.val=16 ∧ a11.val=0) := by
    have h := good.source_case
    unfold Terminal11ZeroFiveFifthClosed.SourceCase at h
    omega
  refine ⟨a,b,c,d,e,f,{
    prior := old
    low_arm := low
    source_value := rfl
    entry := entry
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    link6 := link6
    link8 := link8
    link10 := link10
    gate5 := gate5
    gate7 := gate7
    gate9 := gate9
    q6 := q6
    q7 := q7
    q8 := q8
    q9 := q9
    q10 := q10
    q11 := ?_
    source_port := source
    source_correlations := correlations
    selected_cuts := ⟨c0,e1,link8.symm.trans quot8,link10.symm.trans quot10⟩
    selected_rows := ⟨v9,w18,z10,terminal⟩
    good11 := ⟨j,r,a11,b12,c13,d14,good,j1,goodPort⟩
  }⟩
  simpa only [terminal] using q11raw

theorem caps_phase5_ten_six_low_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (scope : w=5 ∨ w=6)
    (entry : (Q rows base 5).take 4=[7,10,6,w])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    w=5 ∧ ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f : Fin 2,
      ActualProfile width rows base ((Q rows base 5).getD 4 0)
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f := by
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,old⟩ :=
    Terminal5TenSixFuture.caps_phase5_ten_six_future_profile
      width rows hc base hb w scope entry
  have low : A7.val=0 := by
    have bound : A7.val≤1 := Nat.le_of_lt_succ A7.isLt
    have cutCases : A7.val=0 ∨ A7.val=1 := by omega
    rcases cutCases with h0 | h1
    · exact h0
    · have impossible : ([1,7,5] : List Nat)=[1,7,6] :=
        five.symm.trans (old.six_row h1)
      simp at impossible
  have w5 : w=5 :=
    ((Terminal5TenSixFuture.port_values w A5.val A7.val A9.val old.selected).2.1 low).1
  refine ⟨w5,?_⟩
  subst w
  obtain ⟨a,b,c,d,e,f,p⟩ := profile_low_fifth width rows hc base hb
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 old low
  exact ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,a,b,c,d,e,f,p⟩

theorem caps_phase5_ten_six_low_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (scope : w=5 ∨ w=6)
    (entry : (Q rows base 5).take 4=[7,10,6,w])
    (five : (Q rows base 11).take 3=[1,7,5]) :
    w=5 ∧
    SourcePort ((Q rows base 5).getD 4 0)
      (highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5) ∧
    highCarryAt (Q rows base 7) (scalarCarry (base+7)) 5=0 ∧
    highCarryAt (Q rows base 9) (scalarCarry (base+9)) 4=1 ∧
    highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4=1 ∧
    highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3=0 ∧
    (Q rows base 11).take 4=[1,7,5,2] ∧
    highCarryAt (Q rows base 11) (scalarCarry (base+11)) 4=1 ∧
    (((Q rows base 11).getD 4 0=11 ∧
        highCarryAt (Q rows base 11) (scalarCarry (base+11)) 5=1) ∨
      ((Q rows base 11).getD 4 0=16 ∧
        highCarryAt (Q rows base 11) (scalarCarry (base+11)) 5=0)) := by
  obtain ⟨w5,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,a,b,c,d,e,f,p⟩ :=
    caps_phase5_ten_six_low_fifth_profile width rows hc base hb w scope entry five
  obtain ⟨j,r,a11,b12,c13,d14,good,j1,goodPort⟩ := p.good11
  have high11 : highCarryAt (Q rows base 11) (scalarCarry (base+11)) 4=1 := by
    simpa only [j1,↓reduceIte] using good.cut11_four
  refine ⟨w5,?_,p.ccut.symm.trans p.selected_cuts.1,
    p.ecut.symm.trans p.selected_cuts.2.1,
    p.prior.prior.A8cut.symm.trans p.selected_cuts.2.2.1,
    p.prior.prior.A10cut.symm.trans p.selected_cuts.2.2.2,p.q11,high11,?_⟩
  · simpa only [p.acut] using p.source_port
  · simpa only [good.value,good.acut] using goodPort

#print axioms profile_low_fifth
#print axioms caps_phase5_ten_six_low_fifth_profile
#print axioms caps_phase5_ten_six_low_fifth_values
end W20ScalarT240.Terminal5TenSixLowFifth
