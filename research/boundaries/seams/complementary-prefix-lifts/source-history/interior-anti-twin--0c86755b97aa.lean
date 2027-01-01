import AntiTwinLift
namespace Fusion196.InteriorAntiTwin
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.NestedZeroGluing Fusion196.AntiTwinLift
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem twin_involutive {s:State}(h:good s)(hs:s.started=true):twin (twin s)=s:=by
  obtain ⟨hg,hl,hh,hd0,hd1⟩:=h
  cases s with
  |mk g l hi d st=>
    simp only at *
    have H:g=0∨g=1:=by omega
    rcases H with rfl|rfl
    · have hd:=hd0 rfl
      subst d
      subst st
      simp [twin]
      omega
    · subst st
      simp [twin]
      omega

theorem interval_nonnine {s:State}{P Q:List Nat}
    (h:Walk s (twin s) P Q):∃x∈P,x≠9:=by
  apply Classical.byContradiction
  intro hn
  have h9:∀x∈P,x=9:=by
    intro x hx
    apply Classical.byContradiction
    intro he
    exact hn ⟨x,hx,he⟩
  have he:=nine_walk_high h h9
  simp [twin] at he
  omega

def inserted (H P R:List Nat)(c:Option Nat):Word:=
  ⟨H++P++comp P++P++R,c⟩

theorem insert_step {g:Nat}{s z:State}{H P R H' P' R':List Nat}{c c':Option Nat}
    (hs:good s)(hstart:s.started=true)
    (hH:Walk (initial g) s H H')(hP:Walk s (twin s) P P')
    (hR:∃ys, Walk (twin s) z R ys ∧ Terminal z c ∧
      ys++(terminalExtra z c).toList=R' ∧ terminalCenter z c=c'):
    ClockStep g (inserted H P R c) (inserted H' P' R' c'):=by
  obtain ⟨ys,hW,hT,hY,hC⟩:=hR
  have hcomp:=comp_walk hs hP
  rw [twin_involutive hs hstart] at hcomp
  refine ⟨z,H'++P'++comp P'++P'++ys,?_,hT,?_,hC⟩
  · exact appendWalk (appendWalk (appendWalk (appendWalk hH hP) hcomp) hP) hW
  · simp only [inserted,List.append_assoc] at *
    rw [hY]

theorem inserted_safe {s:State}{P Q:List Nat}
    (hP:Walk s (twin s) P Q)(H R:List Nat)(c:Option Nat):
    robustSafe (inserted H P R c):=by
  obtain ⟨⟨x,hx,hh⟩,⟨y,hy,hy0,hy11⟩⟩:=
    wrapped_safe P (⟨P++R,c⟩:Word) (interval_nonnine hP) (walk_bound hP)
  constructor
  · exact ⟨x,by simpa [wrap,inserted,List.append_assoc] using List.mem_append_right H hx,hh⟩
  · exact ⟨y,by simpa [wrap,inserted,List.append_assoc] using List.mem_append_right H hy,hy0,hy11⟩

/-- The source interior may hit arbitrarily many palindromes. Two fixed
ordinary cuts with opposite physical ports at every actual clock suffice
to give an independent positive integer Lychrel witness. -/
structure InteriorSeamHistory
    (H P R:Nat→List Nat)(C:Nat→Option Nat)(g:Nat→Nat)(s z:Nat→State) : Prop where
  clockBound:∀t,g t≤1
  startedGood:∀t, good (s t) ∧ (s t).started=true
  prefixWalk:∀t,Walk (initial (g t)) (s t) (H t) (H (t+1))
  interval:∀t,Walk (s t) (twin (s t)) (P t) (P (t+1))
  suffix:∀t,∃ys, Walk (twin (s t)) (z t) (R t) ys ∧ Terminal (z t) (C t) ∧
    ys++(terminalExtra (z t) (C t)).toList=R (t+1) ∧ terminalCenter (z t) (C t)=C (t+1)

theorem history_lift {H P R:Nat→List Nat}{C:Nat→Option Nat}{g:Nat→Nat}{s z:Nat→State}
    (h:InteriorSeamHistory H P R C g s z):Lychrel196.DecimalLychrelExistence:=by
  let W:Nat→Word:=fun t=>inserted (H t) (P t) (R t) (C t)
  have stepW:∀t,CompleteStep (W t) (W (t+1)):=by
    intro t
    exact complete_of_clock (h.clockBound t) (insert_step (h.startedGood t).1 (h.startedGood t).2 (h.prefixWalk t) (h.interval t) (h.suffix t))
  obtain ⟨n,_,hR⟩:=complete_numeric_realization (stepW 0)
  have real:∀t,Realizes (Lychrel196.orbit n t) (W t):=by
    intro t
    induction t with
    |zero=>exact hR
    |succ t ih=>exact complete_numeric_step (stepW t) _ ih
  have nonpal:∀t,¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.orbit n t)):=by
    intro t
    exact real_robust_safe _ _ (real t) (inserted_safe (h.interval t) _ _ _)
  refine ⟨Lychrel196.step n,?_⟩
  intro t
  have he:Lychrel196.orbit (Lychrel196.step n) t=Lychrel196.step (Lychrel196.orbit n t):=by
    induction t with
    |zero=>rfl
    |succ t ih=>simp only [Lychrel196.orbit];rw [ih]
  rw [he]
  exact nonpal t

#print axioms twin_involutive
#print axioms interval_nonnine
#print axioms insert_step
#print axioms history_lift
end Fusion196.InteriorAntiTwin
