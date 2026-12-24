import P196.NeutralNineBoundaryClock.OddTransition

/-! Finite boundary projection of an actual returning neutral LEFT20 cap.
Every source and target row remain physical and independent. A closed
walk in the necessary boundary relation is not a cap witness. -/
namespace NeutralNineBoundaryClock

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge NeutralNineLeftCharge NeutralNineTailBudget

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure BoundaryState where
  run : Nat
  defect : Nat
  carry : Nat
  deriving DecidableEq, Repr

def GoodBoundary (t : Nat) (s : BoundaryState) : Prop :=
  s.run≤19 ∧ s.defect≤18 ∧ s.defect≠9 ∧ s.carry≤1 ∧
  if t%2=0 then
    (s.carry=0 ∧ 4≤s.defect ∧ s.defect≤8) ∨
    (s.carry=1 ∧ 10≤s.defect ∧ s.defect≤14)
  else
    (s.carry=0 ∧ s.defect≤4) ∨
    (s.carry=1 ∧ 14≤s.defect)

def BoundaryEdge (t : Nat) (s z : BoundaryState) : Prop :=
  if t%2=0 then
    z.carry=1-s.carry ∧ z.run+1=s.run+move t ∧
      z.defect=oppositeBand s.defect
  else
    z.carry=s.carry ∧
    ((s.defect=4+10*s.carry ∧ s.run+move t<z.run) ∨
     (s.defect≠4+10*s.carry ∧ z.run=s.run+move t ∧
       ∃ a : Fin 2, (s.defect+a.val)/10=s.carry ∧
         z.defect=(s.defect+a.val)%10+(s.defect+(1-s.carry))%10))

instance (t : Nat) (s : BoundaryState) : Decidable (GoodBoundary t s) := by
  unfold GoodBoundary
  infer_instance
instance (t : Nat) (s z : BoundaryState) : Decidable (BoundaryEdge t s z) := by
  let p : Fin 2 → Prop := fun a =>
    (s.defect+a.val)/10=s.carry ∧
      z.defect=(s.defect+a.val)%10+(s.defect+(1-s.carry))%10
  letI : Decidable (∃ a : Fin 2, p a) :=
    decidable_of_iff (p 0 ∨ p 1) (Fin.exists_fin_two (p:=p)).symm
  unfold BoundaryEdge
  infer_instance

def RealizesBoundary (P : Nat → List Nat) (t : Nat) (s : BoundaryState) : Prop :=
  s.run=tailNines (P t) ∧ s.carry=leftCarry (P t) t ∧
    ∃ A, P t=A++[s.defect]++List.replicate s.run 9

private theorem defect_unique (P A B : List Nat) (x y r : Nat)
    (hp : P=A++[x]++List.replicate r 9)
    (hq : P=B++[y]++List.replicate r 9) : x=y := by
  have he := (List.append_left_inj (List.replicate r 9)).mp (hp.symm.trans hq)
  simpa using congrArg List.getLast? he

private theorem boundary_exists (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t)
    (t : Nat) (ht : t<228) :
    ∃ s, GoodBoundary t s ∧ RealizesBoundary P t s := by
  rcases tailNines_decompose (P t) with hall | ⟨A,x,hx,hp⟩
  · have hl := congrArg List.length hall
    simp only [hw t ht,List.length_replicate] at hl
    exact False.elim (NonSaturation.no_nine_row P hw hL t ht
      (by simpa only [← hl] using hall))
  · let s : BoundaryState := ⟨tailNines (P t),x,leftCarry (P t) t⟩
    have hr := NonSaturation.tail_at_most_nineteen P hw hL t ht
    have hb : x≤18 := (hL t ht).1 x (by rw [hp]; simp)
    have hc : leftCarry (P t) t≤1 :=
      exit_bound (P t++[9,9]) _ (low_in_bound t) (hL t ht).1
    refine ⟨s,?_,rfl,rfl,A,hp⟩
    change tailNines (P t)≤19 ∧ x≤18 ∧ x≠9 ∧ leftCarry (P t) t≤1 ∧ _
    refine ⟨hr,hb,hx,hc,?_⟩
    by_cases he : t%2=0
    · simp only [if_pos he]
      obtain ⟨B,y,hy,hq,hband⟩ := left20_even_defect_bands P hw hL hC t ht he
      have hxy := defect_unique (P t) A B x y (tailNines (P t)) hp hq
      simpa only [← hxy] using hband
    · simp only [if_neg he]
      exact left_caps_odd_same_carry_defect P hL hC t x (tailNines (P t)) A ht
        (by omega) hp hx

/-- Necessary finite cyclic boundary trace of the actual cap, including
the literal final227-to0 transition and all independent cap rows. -/
theorem left20_boundary_trace (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20) (hL : LeftCaps228 P)
    (hC : ∀ t, t<228 → t%2=1 →
      leftCarry (P ((t+1)%228)) ((t+1)%228)=leftCarry (P t) t) :
    ∃ S : Fin 228 → BoundaryState, ∀ t : Fin 228,
      GoodBoundary t.val (S t) ∧ RealizesBoundary P t.val (S t) ∧
      BoundaryEdge t.val (S t)
        (S ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩) := by
  classical
  have hex := fun t : Fin 228 => boundary_exists P hw hL hC t.val t.isLt
  let S : Fin 228 → BoundaryState := fun t => Classical.choose (hex t)
  have hs : ∀ t, GoodBoundary t.val (S t) ∧ RealizesBoundary P t.val (S t) :=
    fun t => Classical.choose_spec (hex t)
  refine ⟨S,?_⟩
  intro t
  let j : Fin 228 := ⟨(t.val+1)%228,Nat.mod_lt _ (by decide)⟩
  have hsource := hs t
  have htarget := hs j
  refine ⟨hsource.1,hsource.2,?_⟩
  rcases hsource.2 with ⟨hr,hc,A,hp⟩
  rcases htarget.2 with ⟨hr',hc',B,hp'⟩
  have hnon : (S t).defect≠9 := hsource.1.2.2.1
  have hm : (j.val)%76=(t.val+1)%76 :=
    Nat.mod_mod_of_dvd (t.val+1) (by decide : 76∣228)
  have hE := hL t.val t.isLt
  have hE' := hL j.val j.isLt
  change BoundaryEdge t.val (S t) (S j)
  unfold BoundaryEdge
  by_cases he : t.val%2=0
  · rw [if_pos he]
    obtain ⟨D,hD,hRun,hFlip⟩ :=
      even_defect_transport (P t.val) (P j.val) A (S t).defect (S t).run t.val
        (hw _ t.isLt) (hw _ j.isLt) hp hnon he hE hE'.1
    have hD' : P j.val=D++[oppositeBand (S t).defect]++List.replicate (S j).run 9 := by
      simpa only [hr'] using hD
    have hx := defect_unique (P j.val) B D (S j).defect
      (oppositeBand (S t).defect) (S j).run hp' hD'
    refine ⟨?_,?_,hx⟩
    · rw [hc',hc]
      simpa only [leftCarry,hm] using hFlip
    · simpa only [hr'] using hRun
  · rw [if_neg he]
    have ho : t.val%2=1 := by omega
    have hSame : leftCarry (P j.val) (t.val+1)=leftCarry (P t.val) t.val := by
      have hsame0 := hC t.val t.isLt ho
      change leftCarry (P j.val) j.val=leftCarry (P t.val) t.val at hsame0
      simpa only [leftCarry,hm] using hsame0
    have hNo := NonSaturation.no_nine_row P hw hL j.val j.isLt
    have hTrans := odd_defect_transition (P t.val) (P j.val) A
      (S t).defect (S t).run t.val (hw _ t.isLt) (hw _ j.isLt)
      hp hnon ho hE hSame hNo
    dsimp only at hTrans
    refine ⟨?_,?_⟩
    · rw [hc',hc]
      exact hC t.val t.isLt ho
    · rcases hTrans with hGain | ⟨hNot,hRun,ha,hLow,hY,D,hD⟩
      · exact Or.inl (by simpa only [hr',hc] using hGain)
      · apply Or.inr
        refine ⟨by simpa only [hc] using hNot,?_,?_⟩
        · simpa only [hr'] using hRun
        · let a := exitCarry A (tableFrame (t.val%76)).lowIn
          refine ⟨⟨a,by omega⟩,?_,?_⟩
          · simpa only [hc] using hLow
          · have hD' : P j.val=
                D++[((S t).defect+a)%10+((S t).defect+(1-leftCarry (P t.val) t.val))%10]++
                  List.replicate (S j).run 9 := by
              simpa only [a,hr'] using hD
            have hx := defect_unique (P j.val) B D (S j).defect
              (((S t).defect+a)%10+((S t).defect+(1-leftCarry (P t.val) t.val))%10)
              (S j).run hp' hD'
            simpa only [hc] using hx

#print axioms left20_boundary_trace
end NeutralNineBoundaryClock
