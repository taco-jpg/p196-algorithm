import P196.DigitCarry.RunDynamics.SharpReserves.Selection

/-! Uniform bounds for every binary clock. Actual trajectories instantiate
the clock below; abstract schedules are never asserted to be realizable. -/

namespace PaperSharpReserves

open DecimalDigits FoldedDecimal PaperCompanionRuns PaperBandBudgets
open OverflowCarryNormalization CarryHistory

def FastCycle (s : Nat) : Prop := s∈[0,6,12,18]
def SixCycle (s : Nat) : Prop := s∈[2,4,8,16,14,10]
instance (s : Nat) : Decidable (FastCycle s) := by unfold FastCycle; infer_instance
instance (s : Nat) : Decidable (SixCycle s) := by unfold SixCycle; infer_instance

theorem fast_phase (s : Nat) (hs : FastCycle s) :
    FastCycle (P196.Agent3.phase s) ∧ Eligible s ∧ s≤18 := by
  unfold FastCycle at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl <;> decide

theorem six_phase (s : Nat) (hs : SixCycle s) :
    SixCycle (P196.Agent3.phase s) ∧ (Eligible s ∨ Eligible (P196.Agent3.phase s)) ∧ s≤18 ∧ s≠9 := by
  unfold SixCycle at hs
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem fast_iter (s t : Nat) (hs : FastCycle s) : FastCycle (P196.Agent3.iterPhase t s) := by
  induction t with
  | zero => exact hs
  | succ t ih => rw [iterPhase_succ_right]; exact (fast_phase _ ih).1

theorem six_iter (s t : Nat) (hs : SixCycle s) : SixCycle (P196.Agent3.iterPhase t s) := by
  induction t with
  | zero => exact hs
  | succ t ih => rw [iterPhase_succ_right]; exact (six_phase _ ih).1

theorem extend_two (clock label : Nat→Nat) (t l r m : Nat)
    (h : Selection clock label t l r m) (hb : ∀i,clock i≤1) (he : Eligible (label t)) :
    ∃ l' r' m',Selection clock label (t+2) l' r' m' ∧ l'+r'≤l+r+3 := by
  have h0:=hb t
  have h1:=hb (t+1)
  by_cases hz : clock t=0 ∧ clock (t+1)=0
  · exact ⟨l+1,r+1,m+1,Selection.pair h hz.1 hz.2 he,by omega⟩
  · refine ⟨(l+1)+1,(r+1-clock t)+1-clock (t+1),m,
      Selection.single (Selection.single h),?_⟩
    omega

theorem extend_three (clock label : Nat→Nat) (t l r m : Nat)
    (h : Selection clock label t l r m) (hb : ∀i,clock i≤1)
    (he : Eligible (label t) ∨ Eligible (label (t+1))) :
    ∃ l' r' m',Selection clock label (t+3) l' r' m' ∧ l'+r'≤l+r+5 := by
  have h0:=hb t
  have h1:=hb (t+1)
  have h2:=hb (t+2)
  by_cases hz : clock t=0 ∧ clock (t+1)=0 ∧ clock (t+2)=0
  · rcases he with he|he
    · have hh:=Selection.single (Selection.pair h hz.1 hz.2.1 he)
      refine ⟨(l+1)+1,(r+1)+1-clock (t+2),m+1,hh,?_⟩
      omega
    · have hh:=Selection.pair (Selection.single h) hz.2.1 hz.2.2 he
      refine ⟨(l+1)+1,(r+1-clock t)+1,m+1,?_,?_⟩
      · simpa only [Nat.add_assoc] using hh
      · omega
  · refine ⟨((l+1)+1)+1,((r+1-clock t)+1-clock (t+1))+1-clock (t+2),m,
      Selection.single (Selection.single (Selection.single h)),?_⟩
    omega

def reserveFast (t : Nat) : Nat := (3*t+1)/2
def reserveSix (t : Nat) : Nat := (5*t+2)/3

theorem fast_selection (clock label : Nat→Nat) (hb : ∀i,clock i≤1)
    (he : ∀i,Eligible (label i)) (t : Nat) :
    ∃ l r m,Selection clock label t l r m ∧ l+r≤reserveFast t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hz : t=0
    · subst t
      exact ⟨0,0,0,Selection.nil,by decide⟩
    by_cases ho : t=1
    · subst t
      exact ⟨1,1-clock 0,0,Selection.single Selection.nil,by unfold reserveFast; omega⟩
    let k:=t-2
    have ht : t=k+2 := by omega
    obtain ⟨l,r,m,hp,hbnd⟩:=ih k (by omega)
    obtain ⟨l',r',m',hp',hbnd'⟩:=extend_two clock label k l r m hp hb (he k)
    refine ⟨l',r',m',?_,?_⟩
    · rwa [ht]
    · unfold reserveFast at *
      omega

theorem six_selection (clock label : Nat→Nat) (hb : ∀i,clock i≤1)
    (he : ∀i,Eligible (label i) ∨ Eligible (label (i+1))) (t : Nat) :
    ∃ l r m,Selection clock label t l r m ∧ l+r≤reserveSix t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hz : t=0
    · subst t
      exact ⟨0,0,0,Selection.nil,by decide⟩
    by_cases ho : t=1
    · subst t
      exact ⟨1,1-clock 0,0,Selection.single Selection.nil,by unfold reserveSix; omega⟩
    by_cases htwo : t=2
    · subst t
      exact ⟨2,(1-clock 0)+1-clock 1,0,Selection.single (Selection.single Selection.nil),
        by unfold reserveSix; omega⟩
    let k:=t-3
    have ht : t=k+3 := by omega
    obtain ⟨l,r,m,hp,hbnd⟩:=ih k (by omega)
    obtain ⟨l',r',m',hp',hbnd'⟩:=extend_three clock label k l r m hp hb (he k)
    refine ⟨l',r',m',?_,?_⟩
    · rwa [ht]
    · unfold reserveSix at *
      omega

theorem reserveFast_mono (t u : Nat) (h : t≤u) : reserveFast t≤reserveFast u := by
  unfold reserveFast
  omega

theorem reserveSix_mono (t u : Nat) (h : t≤u) : reserveSix t≤reserveSix u := by
  unfold reserveSix
  omega

/-- Every actual clock, every starting phase in the fast class, arbitrary exterior. -/
theorem fast_protected_core (q : Nat→Nat) (L a b s t : Nat)
    (ha : Admissible L q) (hb : b≤L) (hr : Band q a b s)
    (hs : FastCycle s) (hsize : a+reserveFast t<b) :
    ∃ l r m,Selection (clockAt q L) (fun j=>P196.Agent3.iterPhase j s) t l r m ∧
      l+r≤reserveFast t ∧ a+l<b-r ∧
      Band (iterPairs q L t).2 (a+l) (b-r) (P196.Agent3.iterPhase t s) ∧
      (b-a)-reserveFast t≤(b-r)-(a+l) := by
  obtain ⟨l,r,m,hsel,hbnd⟩:=fast_selection (clockAt q L) (fun j=>P196.Agent3.iterPhase j s)
    (fun j=>clock_bit q L j ha) (fun j=>(fast_phase _ (fast_iter s j hs)).2.1) t
  have hn:=(fast_phase s hs).2.1.2.1
  refine ⟨l,r,m,hsel,hbnd,by omega,
    selected_core q L a b s t l r m ha (by omega) hb hr hn hsel (by omega),by omega⟩

/-- The six-cycle estimate holds at every starting phase, including 4 and 14. -/
theorem six_protected_core (q : Nat→Nat) (L a b s t : Nat)
    (ha : Admissible L q) (hb : b≤L) (hr : Band q a b s)
    (hs : SixCycle s) (hsize : a+reserveSix t<b) :
    ∃ l r m,Selection (clockAt q L) (fun j=>P196.Agent3.iterPhase j s) t l r m ∧
      l+r≤reserveSix t ∧ a+l<b-r ∧
      Band (iterPairs q L t).2 (a+l) (b-r) (P196.Agent3.iterPhase t s) ∧
      (b-a)-reserveSix t≤(b-r)-(a+l) := by
  have he (j : Nat) : Eligible (P196.Agent3.iterPhase j s) ∨ Eligible (P196.Agent3.iterPhase (j+1) s) := by
    rw [iterPhase_succ_right]
    exact (six_phase _ (six_iter s j hs)).2.1
  obtain ⟨l,r,m,hsel,hbnd⟩:=six_selection (clockAt q L) (fun j=>P196.Agent3.iterPhase j s)
    (fun j=>clock_bit q L j ha) he t
  refine ⟨l,r,m,hsel,hbnd,by omega,
    selected_core q L a b s t l r m ha (by omega) hb hr (six_phase s hs).2.2.2 hsel (by omega),
    by omega⟩

end PaperSharpReserves
