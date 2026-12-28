import P196.N228ClosingPrefix85.Phase75TailTerminalSources

/-! Leading and terminal restrictions for one full physical tail lap.
The four leading columns use actual0--3, with the same suffix exits.
No selected-family, fixed length, mass or equal-lap premise is inserted. -/
namespace N228ClosingPrefix85.Phase75TailBoundarySources
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge Phase75ThreeTailReturn Phase75TailLapCycle Phase75TailTerminalSources
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem table0_boundary : tableFrame 0=f0 := rfl
private theorem table1_boundary : tableFrame 1=f1 := rfl
private theorem table2_boundary : tableFrame 2=f2 := rfl
private theorem table3_boundary : tableFrame 3=f3 := rfl

private theorem first_four_head_scalar (a b c u0 u1 u2 u3 : Nat)
    (ha : a≤18) (hu0 : u0≤1) (hu1 : u1≤1) (hu2 : u2≤1) (hu3 : u3≤1)
    (hb : b=(a+1)%10+3+(a+u0)/10)
    (hg1 : (b+u1)/10=1)
    (hc : c=(b+1)%10+(b+u1)%10)
    (hg3 : (c%10+4+(c+u2)/10+u3)/10=1) :
    (a=8 ∨ a=17 ∨ a=18) ∧
    (b=12 ∨ b=13) ∧ 5≤c ∧ c≤8 ∧ (c+u2)/10=0 := by
  have hq0 : (a+u0)/10≤1 := by omega
  have hm0 : (a+1)%10<10 := Nat.mod_lt _ (by decide)
  have hbmax : b≤13 := by omega
  have hbmin : 9≤b := by omega
  have qb : (b+1)/10=1 := by omega
  have db := Nat.mod_add_div (b+1) 10
  have dgu := Nat.mod_add_div (b+u1) 10
  rw [qb] at db
  rw [hg1] at dgu
  have hcmax : c≤8 := by omega
  have hcq : (c+u2)/10=0 := by omega
  have hcm : c%10=c := Nat.mod_eq_of_lt (by omega)
  have gg := hg3
  rw [hcq,hcm] at gg
  have hcmin : 5≤c := by omega
  have hb12 : 12≤b := by omega
  have hbcases : b=12 ∨ b=13 := by omega
  have qa : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have qh : (a+u0)/10=0 ∨ (a+u0)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have hacases : a=8 ∨ a=17 ∨ a=18 := by
    rcases qa with qa|qa <;> rcases qh with qh|qh
    all_goals rw [qa] at da
    all_goals rw [qh] at hb
    all_goals omega
  exact ⟨hacases,hbcases,hcmin,hcmax,hcq⟩

def InitialHeadData (A : Nat → List Nat) : Prop :=
  ∃ (a b c : Nat) (B C D E : List Nat),
    bounded B ∧ bounded C ∧ bounded D ∧ bounded E ∧
    A 0=a::B ∧ A 1=b::C ∧ A 2=c::D ∧ A 3=(c+4)::E ∧
    (a=8 ∨ a=17 ∨ a=18) ∧ (b=12 ∨ b=13) ∧ 5≤c ∧ c≤8 ∧
    b=(a+1)%10+3+(a+exitCarry B.reverse 1)/10 ∧
    (b+exitCarry C.reverse 0)/10=1 ∧
    c=(b+1)%10+(b+exitCarry C.reverse 0)%10 ∧
    (c+exitCarry D.reverse 1)/10=0 ∧
    (c+4+exitCarry E.reverse 0)/10=1

private theorem initial_head_data (A : Nat → List Nat) (hne : A 0≠[])
    (h0 : Accept f0 (A 0) (A 1))
    (h1 : Accept f1 (A 1) (A 2))
    (h2 : Accept f2 (A 2) (A 3))
    (h3 : Accept f3 (A 3) (A 4)) : InitialHeadData A := by
  cases hA0 : A 0 with
  | nil => exact False.elim (hne hA0)
  | cons a B =>
    have e0 : Accept f0 (a::B) (A 1) := by simpa only [hA0] using h0
    have ba : a≤18 := e0.1 a (by simp)
    have bB : bounded B := fun x hx => e0.1 x (by simp [hx])
    have u0 := exit_bound B.reverse 1 (by decide)
      (fun x hx => bB x (List.mem_reverse.mp hx))
    have w0 := ((accept0 (a::B) (A 1)).mp e0).2
    rw [high_cons] at w0
    obtain ⟨C,hC⟩ := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.even_head_exact a B (A 1) 1 1
      (exitCarry (a::B) 1) (3+(a+exitCarry B.reverse 1)/10) 5 w0
    let b := (a+1)%10+3+(a+exitCarry B.reverse 1)/10
    have hA1 : A 1=b::C := by simpa only [b,Nat.add_assoc] using hC
    have e1 : Accept f1 (b::C) (A 2) := by simpa only [hA1] using h1
    have bC : bounded C := fun x hx => e1.1 x (by simp [hx])
    have u1 := exit_bound C.reverse 0 (by decide)
      (fun x hx => bC x (List.mem_reverse.mp hx))
    have g1 := ((accept1 (b::C) (A 2)).mp e1).2.1
    rw [high_cons] at g1
    have w1 := ((accept1 (b::C) (A 2)).mp e1).2.2
    obtain ⟨D,hD⟩ := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.odd_head_exact b C (A 2) 1 0
      (5+exitCarry (b::C) 1) 5 10 w1
    let c := (b+1)%10+(b+exitCarry C.reverse 0)%10
    change A 2=c::D at hD
    have e2 : Accept f2 (c::D) (A 3) := by simpa only [hD] using h2
    have bD : bounded D := fun x hx => e2.1 x (by simp [hx])
    have u2 := exit_bound D.reverse 1 (by decide)
      (fun x hx => bD x (List.mem_reverse.mp hx))
    have w2 := ((accept2 (c::D) (A 3)).mp e2).2
    rw [high_cons] at w2
    obtain ⟨E,hE⟩ := N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.even_head_exact c D (A 3) 0 1
      (exitCarry (c::D) 0) (4+(c+exitCarry D.reverse 1)/10) 2 w2
    let w := c%10+4+(c+exitCarry D.reverse 1)/10
    have hA3 : A 3=w::E := by
      simpa only [w,Nat.add_zero,Nat.add_assoc] using hE
    have e3 : Accept f3 (w::E) (A 4) := by simpa only [hA3] using h3
    have bE : bounded E := fun x hx => e3.1 x (by simp [hx])
    have u3 := exit_bound E.reverse 0 (by decide)
      (fun x hx => bE x (List.mem_reverse.mp hx))
    have g3 := ((accept3 (w::E) (A 4)).mp e3).2.1
    rw [high_cons] at g3
    have facts := first_four_head_scalar a b c
      (exitCarry B.reverse 1) (exitCarry C.reverse 0)
      (exitCarry D.reverse 1) (exitCarry E.reverse 0)
      ba u0 u1 u2 u3 rfl g1 rfl g3
    have cm : c%10=c := Nat.mod_eq_of_lt (by omega)
    have hA3full : A 3=(c+4)::E := by
      simpa only [w,cm,facts.2.2.2.2,Nat.add_zero] using hA3
    have g3full : (c+4+exitCarry E.reverse 0)/10=1 := by
      simpa only [w,cm,facts.2.2.2.2,Nat.add_zero] using g3
    exact ⟨a,b,c,B,C,D,E,bB,bC,bD,bE,hA0,hA1,hD,hA3full,
      facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,
      rfl,g1,rfl,facts.2.2.2.2,g3full⟩

/-- Removing the actual first coefficient preserves its real forward-zero
port, while the reverse port stays correlated with that coefficient. -/
def TailLeadingData (R : List Nat) (A : Nat → List Nat) : Prop :=
  ∃ (r : Nat) (U : List Nat),
    bounded U ∧ R=r::U ∧ exitCarry U 0=0 ∧
    A 0=(2*r+exitCarry U.reverse 0)::(NeutralRunInverse.aligned U 0 0++[4]) ∧
    ((r=4 ∧ exitCarry U.reverse 0=0) ∨
     (r=8 ∧ exitCarry U.reverse 0=1) ∨
     (r=9 ∧ exitCarry U.reverse 0=0))

/-- A simultaneous two-end removal from one physical word, with the exact
forward and reverse middle ports retained separately. -/
def PairedTailData (R : List Nat) : Prop :=
  ∃ (r a : Nat) (M : List Nat),
    bounded M ∧ R=r::(M++[a]) ∧
    ((r=4 ∧ exitCarry M.reverse 0=0) ∨
     (r=8 ∧ exitCarry M.reverse 0=1) ∨
     (r=9 ∧ exitCarry M.reverse 0=0)) ∧
    ((a=0 ∧ exitCarry M 0=1) ∨
     (a=5 ∧ exitCarry M 0=0)) ∧
    (a=5 → r≠8 → ZeroPortTail M)

def TailBoundaryData (R : List Nat) (A : Nat → List Nat) : Prop :=
  TerminalTailData R A ∧ InitialHeadData A ∧ TailLeadingData R A ∧ PairedTailData R

private theorem leading_data (R : List Nat) (A : Nat → List Nat)
    (hR0 : ZeroPortTail R)
    (hstart : A 0=NeutralRunInverse.aligned R 0 0++[4])
    (heads : InitialHeadData A) : TailLeadingData R A := by
  rcases heads with ⟨a,b,c,B,C,D,E,bB,bC,bD,bE,hA0,hA1,hA2,hA3,
    acases,bcases,cmin,cmax,eq0,g1,eq1,g2,g3⟩
  cases hR : R with
  | nil =>
    have hs : A 0=[4] := by
      simpa only [hR,NeutralRunInverse.aligned,digits,List.reverse_nil,
        List.zipWith_nil_left,List.nil_append] using hstart
    have ha : a=4 := (List.cons.inj (hA0.symm.trans hs)).1
    rcases acases with hz|hz|hz <;> omega
  | cons r U =>
    have bU : bounded U := fun x hx =>
      hR0.bound x (by simp [hR,hx])
    have hu : exitCarry U.reverse 0≤1 :=
      exit_bound U.reverse 0 (by decide)
        (fun x hx => bU x (List.mem_reverse.mp hx))
    have hg : (r+exitCarry U.reverse 0)/10=0 := by
      simpa only [hR,high_cons] using hR0.high
    have hsum : r+exitCarry U.reverse 0<10 := by omega
    have hrsmall : r<10 := by omega
    have hrdiv : r/10=0 := by omega
    have hlU : exitCarry U 0=0 := by
      simpa only [hR,exitCarry,Nat.add_zero,hrdiv] using hR0.low
    have hRstart :
        A 0=(2*r+exitCarry U.reverse 0)::(NeutralRunInverse.aligned U 0 0++[4]) := by
      simpa only [hR,aligned_cons,Nat.add_zero,Nat.mod_eq_of_lt hrsmall,
        Nat.mod_eq_of_lt hsum,hrdiv,List.cons_append,Nat.two_mul,Nat.add_assoc] using hstart
    have ha : a=2*r+exitCarry U.reverse 0 :=
      (List.cons.inj (hA0.symm.trans hRstart)).1
    have hcases :
        (r=4 ∧ exitCarry U.reverse 0=0) ∨
        (r=8 ∧ exitCarry U.reverse 0=1) ∨
        (r=9 ∧ exitCarry U.reverse 0=0) := by
      rcases acases with hz|hz|hz
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr (Or.inl ⟨by omega,by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega,by omega⟩)
    exact ⟨r,U,bU,hR,hlU,hRstart,hcases⟩


private theorem paired_tail_data (R : List Nat) (A : Nat → List Nat)
    (terminal : TerminalTailData R A) (leading : TailLeadingData R A) :
    PairedTailData R := by
  rcases terminal with ⟨P,V,a,d,bP,bPimage,bV,hRlast,hPrev,hA0,hA1,hV,hVlo,lastcases⟩
  rcases leading with ⟨r,U,bU,hRhead,hUlo,hAhead,headcases⟩
  have hrsmall : r<10 := by
    rcases headcases with hz|hz|hz <;> omega
  have hasmall : a<10 := by
    rcases lastcases with hz|hz <;> omega
  have hadiv : a/10=0 := by omega
  cases hP : P with
  | nil =>
    have hsingle : R=[a] := by simpa only [hP,List.nil_append] using hRlast
    have he : r=a := (List.cons.inj (hRhead.symm.trans hsingle)).1
    rcases headcases with hr|hr|hr <;> rcases lastcases with ha|ha <;> omega
  | cons p M =>
    have he : p::(M++[a])=r::U := by
      simpa only [hP,List.cons_append] using hRlast.symm.trans hRhead
    have hpr : p=r := (List.cons.inj he).1
    have hU : U=M++[a] := (List.cons.inj he).2.symm
    have hpdiv : p/10=0 := by omega
    have bM : bounded M := fun x hx => bP x (by simp [hP,hx])
    have hRfull : R=r::(M++[a]) := by simpa only [hU] using hRhead
    have hrev : exitCarry U.reverse 0=exitCarry M.reverse 0 := by
      simp only [hU,List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,exit_append,exitCarry,Nat.add_zero,hadiv]
    have mhcases :
        (r=4 ∧ exitCarry M.reverse 0=0) ∨
        (r=8 ∧ exitCarry M.reverse 0=1) ∨
        (r=9 ∧ exitCarry M.reverse 0=0) := by
      simpa only [hrev] using headcases
    have mlcases : (a=0 ∧ exitCarry M 0=1) ∨
        (a=5 ∧ exitCarry M 0=0) := by
      rcases lastcases with hz|hz
      · left
        refine ⟨hz.1,?_⟩
        simpa only [hP,exitCarry,Nat.add_zero,hpdiv] using hz.2.1
      · right
        refine ⟨hz.1,?_⟩
        simpa only [hP,exitCarry,Nat.add_zero,hpdiv] using hz.2.1
    have hinner : a=5 → r≠8 → ZeroPortTail M := by
      intro ha5 hr8
      have hlo : exitCarry M 0=0 := by
        rcases mlcases with hz|hz
        · omega
        · exact hz.2
      have hhi : exitCarry M.reverse 0=0 := by
        rcases mhcases with hz|hz|hz
        · exact hz.2
        · exact False.elim (hr8 hz.1)
        · exact hz.2
      exact ⟨bM,hlo,hhi⟩
    exact ⟨r,a,M,bM,hRfull,mhcases,mlcases,hinner⟩

/-- The leading and terminal descriptions constrain one R and one A,
with all original75 edges retained in the same witness. -/
theorem tail_lap_boundary_sources (R S : List Nat) (A : Nat → List Nat)
    (h : TailLap R S A) : TailLap R S A ∧ TailBoundaryData R A := by
  have terminal := (tail_lap_terminal_sources R S A h).2
  have hne : A 0≠[] := by
    have hp : 0<(A 0).length := by
      rw [h.start,List.length_append,List.length_singleton]
      omega
    intro hn
    have hz : (A 0).length=0 := by simp only [hn,List.length_nil]
    omega
  have h0 : Accept f0 (A 0) (A 1) := by
    simpa only [table0_boundary] using h.edges 0 (by decide)
  have h1 : Accept f1 (A 1) (A 2) := by
    simpa only [table1_boundary] using h.edges 1 (by decide)
  have h2 : Accept f2 (A 2) (A 3) := by
    simpa only [table2_boundary] using h.edges 2 (by decide)
  have h3 : Accept f3 (A 3) (A 4) := by
    simpa only [table3_boundary] using h.edges 3 (by decide)
  have heads := initial_head_data A hne h0 h1 h2 h3
  have leading := leading_data R A h.left h.start heads
  exact ⟨h,terminal,heads,leading,paired_tail_data R A terminal leading⟩

theorem tail_step_head_obstruction (R S U : List Nat) (r : Nat)
    (h : TailStep R S) (he : R=r::U)
    (h4 : r≠4) (h8 : r≠8) (h9 : r≠9) : False := by
  rcases h with ⟨A,hA⟩
  rcases (tail_lap_boundary_sources R S A hA).2.2.2.1 with
    ⟨r0,U0,bU,hR,hU,hA0,hcases⟩
  have hh : r=r0 := (List.cons.inj (he.symm.trans hR)).1
  rcases hcases with hz|hz|hz
  · exact h4 (hh.trans hz.1)
  · exact h8 (hh.trans hz.1)
  · exact h9 (hh.trans hz.1)

theorem tail_cycle_boundary_sources (R : Fin 3 → List Nat)
    (A : Fin 3 → Nat → List Nat) (h : TailCycle R A) :
    TailCycle R A ∧ ∀ k, TailBoundaryData (R k) (A k) := by
  exact ⟨h,fun k =>
    (tail_lap_boundary_sources (R k) (R (nextLap k)) (A k) (h k)).2⟩

theorem tail_cycle_head_obstruction (R : Fin 3 → List Nat)
    (A : Fin 3 → Nat → List Nat) (h : TailCycle R A)
    (k : Fin 3) (U : List Nat) (r : Nat) (he : R k=r::U)
    (h4 : r≠4) (h8 : r≠8) (h9 : r≠9) : False := by
  exact tail_step_head_obstruction (R k) (R (nextLap k)) U r
    ⟨A k,h k⟩ he h4 h8 h9

theorem first228_head_terminal_boundary
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) :
    N228Construction.First228 Q ∧
    TailCycle (seamTails Q) (fun k i => Q ((76*k.val+76+i)%228)) ∧
    ∀ k, TailBoundaryData (seamTails Q k) (fun i => Q ((76*k.val+76+i)%228)) := by
  exact ⟨h,tail_cycle_boundary_sources (seamTails Q)
    (fun k i => Q ((76*k.val+76+i)%228)) (first228_tail_cycle Q h)⟩

#print axioms tail_lap_boundary_sources
#print axioms tail_step_head_obstruction
#print axioms tail_cycle_boundary_sources
#print axioms tail_cycle_head_obstruction
#print axioms first228_head_terminal_boundary
#check "D64B_PHASE75_TAIL_BOUNDARY_SOURCES01_COMPLETE"
end N228ClosingPrefix85.Phase75TailBoundarySources
