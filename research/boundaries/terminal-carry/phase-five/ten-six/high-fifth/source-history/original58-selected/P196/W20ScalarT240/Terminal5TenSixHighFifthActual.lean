import P196.W20ScalarT240.Terminal5TenSixHighFifthAlgebra
import P196.W20ScalarT240.Terminal5TenSixLowFifthActual
import P196.W20ScalarT240.Terminal11SixFourthActual

namespace W20ScalarT240.Terminal5TenSixHighFifth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal5TenSixLowFifth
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

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base w y : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f : Fin 2) : Prop where
  prior : Terminal5TenSixFuture.FutureProfile width rows base w
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10
  high_arm : A7.val=1
  source_value : y=(Q rows base 5).getD 4 0
  entry : (Q rows base 5).take 5=[7,10,6,w,y]
  acut : a.val=highCarryAt (Q rows base 5) (scalarCarry (base+5)) 5
  bcut : b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 5
  ccut : c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 5
  dcut : d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5
  ecut : e.val=highCarryAt (Q rows base 9) (scalarCarry (base+9)) 4
  fcut : f.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4
  gate5 : (y+a.val)/10=0
  link6 : (u6 y a.val+b.val)/10=A6.val
  gate7 : (v7 w (u6 y a.val) b.val+c.val)/10=1
  link8 : (w8 (v7 w (u6 y a.val) b.val) c.val+d.val)/10=A8.val
  gate9 : (z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val+e.val)/10=w-5
  link10 : (t10 (z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val) e.val+f.val)/10=A10.val
  q6 : (Q rows base 6).take 5=[15,0,13,2*w,u6 y a.val]
  q7 : (Q rows base 7).take 5=[10,6,4,2*w-5,v7 w (u6 y a.val) b.val]
  q8 : (Q rows base 8).take 5=[1,13,8,4*w-9,w8 (v7 w (u6 y a.val) b.val) c.val]
  q9 : (Q rows base 9).take 4=[5,12,4*w-10,z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val]
  q10 : (Q rows base 10).take 4=
    [11,5,(if w=5 then 1 else 10),t10 (z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val) e.val]
  q11 : (Q rows base 11).take 4=[1,7,6,output w y a.val b.val c.val d.val e.val f.val]
  terminal_bound : output w y a.val b.val c.val d.val e.val f.val≤7
  selection : Selection w y a.val c.val d.val e.val
    (output w y a.val b.val c.val d.val e.val f.val)
  source_correlations : (y=4 → A6.val=0) ∧ (y=8 ∨ y=9 → A6.val=1)
  old10_zero : A10.val=0
  future11 : ∃ a11 b12 c13 d14 e15 f16 : Fin 2,
    Terminal11SixFourth.ActualProfile width rows base
      (output w y a.val b.val c.val d.val e.val f.val) a11 b12 c13 d14 e15 f16

theorem profile_high_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2)
    (old : Terminal5TenSixFuture.FutureProfile width rows base w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10)
    (high : A7.val=1) :
    ∃ a b c d e f : Fin 2,
      ActualProfile width rows base w ((Q rows base 5).getD 4 0)
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f := by
  let y := (Q rows base 5).getD 4 0
  have scope : w=5 ∨ w=6 := old.scope
  have hw5 : 5≤width := old.width_five
  have hw4 : 4≤width := by omega
  have selectedOld := Terminal5TenSixFuture.port_values w A5.val A7.val A9.val old.selected
  have old5 : highCarryAt (Q rows base 5) (scalarCarry (base+5)) 4=0 :=
    old.prior.A5cut.symm.trans selectedOld.1
  have old7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 4=1 :=
    old.prior.A7cut.symm.trans high
  have old9value : A9.val=w-5 := by
    rcases scope with w5 | w6
    · have zero := selectedOld.2.2.2 ⟨w5,high⟩
      omega
    · have one := (selectedOld.2.2.1 w6).2
      omega
  have old9 : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 3=w-5 :=
    old.prior.A9cut.symm.trans old9value
  have len5 : (Q rows base 5).length=width :=
    (caps_head_data width rows hc (base+5) (by omega)).source_length
  have entry : (Q rows base 5).take 5=[7,10,6,w,y] :=
    extend_four _ 7 10 6 w old.prior.entry (by omega)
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
  have q6 : (Q rows base 6).take 5=[15,0,13,2*w,u6 y a.val] := by
    simpa only [entry,image5 w y a.val scope gate5] using out5
  obtain ⟨b,bcut,out6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 5 (by decide) hw5 5 (by decide)
  change b.val=highCarryAt (Q rows base 6) (scalarCarry (base+6)) 5 at bcut
  change (Q rows base 7).take 5=(step 6 ((Q rows base 6).take 5) b.val).take 5 at out6
  have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt
  have q7 : (Q rows base 7).take 5=[10,6,4,2*w-5,v7 w (u6 y a.val) b.val] := by
    simpa only [q6,image6 w _ b.val scope ub bb] using out6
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
  have gate7 : (v7 w (u6 y a.val) b.val+c.val)/10=1 := rec7.symm
  have wb : w8 (v7 w (u6 y a.val) b.val) c.val≤18 := by unfold w8; omega
  have q8 : (Q rows base 8).take 5=[1,13,8,4*w-9,w8 (v7 w (u6 y a.val) b.val) c.val] := by
    simpa only [q7,image7 w _ c.val scope gate7] using out7
  obtain ⟨d,dcut,out8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 5 (by decide) hw5 4 (by decide)
  change d.val=highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5 at dcut
  change (Q rows base 9).take 4=(step 8 ((Q rows base 8).take 5) d.val).take 4 at out8
  have db : d.val≤1 := Nat.le_of_lt_succ d.isLt
  have q9 : (Q rows base 9).take 4=[5,12,4*w-10,z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val] := by
    simpa only [q8,image8 w _ d.val scope wb db] using out8
  have len8 : (Q rows base 8).length=width :=
    (caps_head_data width rows hc (base+8) (by omega)).source_length
  have rec8 := highCarryAt_eq (Q rows base 8) (scalarCarry (base+8)) 4
    (by rw [len8]; omega)
  change highCarryAt (Q rows base 8) (scalarCarry (base+8)) 4=
    ((Q rows base 8).getD 4 0+highCarryAt (Q rows base 8) (scalarCarry (base+8)) 5)/10 at rec8
  rw [take_value _ _ 5 4 (by decide) q8,←dcut,←old.prior.A8cut] at rec8
  have link8 : (w8 (v7 w (u6 y a.val) b.val) c.val+d.val)/10=A8.val := rec8.symm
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
  have gate9 : (z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val+e.val)/10=w-5 := rec9.symm
  have tb : t10 (z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val) e.val≤18 := by
    unfold t10
    omega
  have q10 : (Q rows base 10).take 4=[11,5,(if w=5 then 1 else 10),t10 (z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val) e.val] := by
    simpa only [q9,image9 w _ e.val scope gate9] using out9
  obtain ⟨f,fcut,out10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 4 (by decide) hw4 4 (by decide)
  change f.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4 at fcut
  change (Q rows base 11).take 4=(step 10 ((Q rows base 10).take 4) f.val).take 4 at out10
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  have q11 : (Q rows base 11).take 4=[1,7,6,output w y a.val b.val c.val d.val e.val f.val] := by
    simpa only [q10,image10 w _ f.val scope tb fb,output] using out10
  have len10 : (Q rows base 10).length=width :=
    (caps_head_data width rows hc (base+10) (by omega)).source_length
  have rec10 := highCarryAt_eq (Q rows base 10) (scalarCarry (base+10)) 3
    (by rw [len10]; omega)
  change highCarryAt (Q rows base 10) (scalarCarry (base+10)) 3=
    ((Q rows base 10).getD 3 0+highCarryAt (Q rows base 10) (scalarCarry (base+10)) 4)/10 at rec10
  rw [take_value _ _ 4 3 (by decide) q10,←fcut,←old.prior.A10cut] at rec10
  have link10 : (t10 (z9 w (w8 (v7 w (u6 y a.val) b.val) c.val) d.val) e.val+f.val)/10=A10.val := rec10.symm
  obtain ⟨a11,b12,c13,d14,e15,f16,future⟩ :=
    Terminal11SixFourth.profile_fourth width rows hc base hb
      (output w y a.val b.val c.val d.val e.val f.val) q11
  have terminal := Terminal11SixFourth.selected_values
    (output w y a.val b.val c.val d.val e.val f.val) a11.val c13.val future.selected
  have picked := selected w y a.val b.val c.val d.val e.val f.val
    scope ab bb cb db eb fb gate5 gate7 gate9 terminal
  have correlations := selected_source_cuts w y a.val b.val c.val d.val e.val
    (output w y a.val b.val c.val d.val e.val f.val) A6.val bb picked.1 link6
  exact ⟨a,b,c,d,e,f,{
    prior := old
    high_arm := high
    source_value := rfl
    entry := entry
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := ecut
    fcut := fcut
    gate5 := gate5
    link6 := link6
    gate7 := gate7
    link8 := link8
    gate9 := gate9
    link10 := link10
    q6 := q6
    q7 := q7
    q8 := q8
    q9 := q9
    q10 := q10
    q11 := q11
    terminal_bound := terminal
    selection := picked.1
    source_correlations := correlations
    old10_zero := link10.symm.trans picked.2
    future11 := ⟨a11,b12,c13,d14,e15,f16,future⟩
  }⟩

theorem caps_phase5_ten_six_high_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (scope : w=5 ∨ w=6)
    (entry : (Q rows base 5).take 4=[7,10,6,w])
    (six : (Q rows base 11).take 3=[1,7,6]) :
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f : Fin 2,
      ActualProfile width rows base w ((Q rows base 5).getD 4 0)
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f := by
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,old⟩ :=
    Terminal5TenSixFuture.caps_phase5_ten_six_future_profile
      width rows hc base hb w scope entry
  have high : A7.val=1 := by
    have bound : A7.val≤1 := Nat.le_of_lt_succ A7.isLt
    have cutCases : A7.val=0 ∨ A7.val=1 := by omega
    rcases cutCases with h0 | h1
    · have impossible : ([1,7,6] : List Nat)=[1,7,5] :=
        six.symm.trans (old.five_row h0)
      simp at impossible
    · exact h1
  obtain ⟨a,b,c,d,e,f,p⟩ := profile_high_fifth width rows hc base hb w
    p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 old high
  exact ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,a,b,c,d,e,f,p⟩

def EitherProfile (width : Nat) (rows : List (List Nat)) (base w : Nat)
    (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2) : Prop :=
  (w=5 ∧ ∃ a b c d e f : Fin 2,
    Terminal5TenSixLowFifth.ActualProfile width rows base ((Q rows base 5).getD 4 0)
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f) ∨
  (∃ a b c d e f : Fin 2,
    ActualProfile width rows base w ((Q rows base 5).getD 4 0)
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f)

theorem profile_either_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2)
    (old : Terminal5TenSixFuture.FutureProfile width rows base w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10) :
    EitherProfile width rows base w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
  have bound : A7.val≤1 := Nat.le_of_lt_succ A7.isLt
  have cutCases : A7.val=0 ∨ A7.val=1 := by omega
  rcases cutCases with low | high
  · have w5 : w=5 :=
      ((Terminal5TenSixFuture.port_values w A5.val A7.val A9.val old.selected).2.1 low).1
    refine Or.inl ⟨w5,?_⟩
    subst w
    exact Terminal5TenSixLowFifth.profile_low_fifth width rows hc base hb
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 old low
  · exact Or.inr (profile_high_fifth width rows hc base hb w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 old high)

theorem caps_phase5_ten_six_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (scope : w=5 ∨ w=6)
    (entry : (Q rows base 5).take 4=[7,10,6,w]) :
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 : Fin 2,
      Terminal5TenSixFuture.FutureProfile width rows base w
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 ∧
      EitherProfile width rows base w
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 := by
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,old⟩ :=
    Terminal5TenSixFuture.caps_phase5_ten_six_future_profile
      width rows hc base hb w scope entry
  exact ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,old,
    profile_either_fifth width rows hc base hb w
      p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 old⟩

theorem caps_phase5_ten_six_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (scope : w=5 ∨ w=6)
    (entry : (Q rows base 5).take 4=[7,10,6,w]) :
    (Q rows base 5).getD 4 0=4 ∨
    (Q rows base 5).getD 4 0=8 ∨
    (Q rows base 5).getD 4 0=9 := by
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,_old,p⟩ :=
    caps_phase5_ten_six_fifth_profile width rows hc base hb w scope entry
  rcases p with ⟨_w5,a,b,c,d,e,f,low⟩ | ⟨a,b,c,d,e,f,high⟩
  · have h := low.source_port
    unfold Terminal5TenSixLowFifth.SourcePort at h
    omega
  · exact selected_values w ((Q rows base 5).getD 4 0) a.val c.val d.val e.val
      (output w ((Q rows base 5).getD 4 0) a.val b.val c.val d.val e.val f.val) high.selection

theorem caps_phase5_ten_six_fifth_nine_high
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (w : Nat) (scope : w=5 ∨ w=6)
    (entry : (Q rows base 5).take 4=[7,10,6,w])
    (nine : (Q rows base 5).getD 4 0=9) :
    ∃ p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f : Fin 2,
      ActualProfile width rows base w ((Q rows base 5).getD 4 0)
        p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 A5 A6 A7 A8 A9 A10 a b c d e f := by
  obtain ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,_old,p⟩ :=
    caps_phase5_ten_six_fifth_profile width rows hc base hb w scope entry
  rcases p with ⟨_w5,a,b,c,d,e,f,low⟩ | ⟨a,b,c,d,e,f,high⟩
  · have h := low.source_port
    unfold Terminal5TenSixLowFifth.SourcePort at h
    omega
  · exact ⟨p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,A5,A6,A7,A8,A9,A10,a,b,c,d,e,f,high⟩

#print axioms profile_high_fifth
#print axioms caps_phase5_ten_six_high_fifth_profile
#print axioms profile_either_fifth
#print axioms caps_phase5_ten_six_fifth_profile
#print axioms caps_phase5_ten_six_fifth_values
#print axioms caps_phase5_ten_six_fifth_nine_high
end W20ScalarT240.Terminal5TenSixHighFifth
