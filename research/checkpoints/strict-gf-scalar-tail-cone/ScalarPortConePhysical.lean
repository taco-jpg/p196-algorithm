import ScalarPortCone
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Fusion196.ScalarPortCone

theorem edge_mem (lowF g : Bool) (p q l d : Nat) (e : Edge)
    (hp : p ∈ ports lowF g) (hq : q < 19) (hl : l < 2) (hd : d < 10)
    (he : edge g p q l d = some e) : e ∈ edges lowF g := by
  unfold edges
  apply List.mem_flatMap.mpr
  refine ⟨p,hp,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨q,List.mem_range.mpr hq,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨l,List.mem_range.mpr hl,?_⟩
  exact List.mem_filterMap.mpr ⟨d,List.mem_range.mpr hd,he⟩

def code (l h d : Nat → Nat → Nat) (t i : Nat) : Nat :=
  20*l t i+10*h t i+d t i

def portGood (lowF : Bool) (g : Nat → Bool)
    (q p : Nat → Nat → Nat) (t i : Nat) : Prop :=
  0 < q t i ∧ p t i ∈ ports lowF (g t)

theorem edge_good_iff (lowF g : Bool) (q r p : Nat) :
    good lowF g ⟨q,r,p⟩ = true ↔ 0 < q ∧ p ∈ ports lowF g := by
  simp [good]

/-- Faithful local original equations suffice: no boundedness or periodicity of
the exterior is assumed.  Time is relative to a putative strict-FG tail regime. -/
theorem no_good_tail (m : Nat → Nat) (g : Nat → Bool)
    (q l h d : Nat → Nat → Nat) (lowF : Bool) (M : Nat)
    (hm : ∀ t, m t ≤ M + t/4 + 1)
    (hNear : ∀ a b, a ≤ b+2 → b ≤ a+2 → m a ≤ m b+1)
    (hm3 : ∀ t, 3 ≤ m t)
    (hClock : ∀ t, g (t+1) = !g t)
    (hq : ∀ t i, i<m t → q t i≤18)
    (hbits : ∀ t i, l t i≤1 ∧ h t i≤1 ∧ d t i≤9)
    (hl : ∀ t i, i<m t → l t (i+1)=(q t i+l t i)/10)
    (hh : ∀ t i, i<m t → h t i=(q t i+h t (i+1))/10)
    (hd : ∀ t i, i<m t → d t (i+1)=if g t then (q t i+h t (i+1))%10 else 0)
    (hFlat : ∀ t i, g t=false → d t i=0)
    (hEmit : ∀ t i, i<m t → q (t+1) i=(q t i+l t i)%10+
      (if g t then d t i else (q t i+h t (i+1))%10))
    (hHead : ∀ t, code l h d t 0 = if g t then 11 else 0)
    (hTail : ∀ t i, i<m t → m t≤i+3 →
      portGood lowF g q (code l h d) t i ∨ i+3=m t) : False := by
  let p := code l h d
  let B := fun i t => ¬ portGood lowF g q p t i ∧ i+3≤m t
  have localEdge : ∀ t i, i<m t →
      portGood lowF g q p t (i+1) →
      (⟨q t i,q (t+1) i,p t i⟩ : Edge) ∈ edges lowF (g t) := by
    intro t i hi hR
    have bl := hbits t i
    have br := hbits t (i+1)
    have hL : p t (i+1)/20=l t (i+1) := by unfold p code;omega
    have hH : (p t (i+1)/10)%2=h t (i+1) := by unfold p code;omega
    have hD : p t (i+1)%10=d t (i+1) := by unfold p code;omega
    apply edge_mem lowF (g t) (p t (i+1)) (q t i) (l t i) (d t i)
      ⟨q t i,q (t+1) i,p t i⟩ hR.2 (by have z := hq t i hi;omega) (by omega) (by omega)
    unfold edge
    simp only [hL,hH,hD,hl t i hi,←hh t i hi]
    cases hg:g t
    · simp [hg,hFlat t i hg,hEmit t i hi,p,code,hh t i hi]
    · simp [hg,hd t i hi,hEmit t i hi,p,code,hh t i hi]

  have hp : ∀ i t, 2≤t → B i t → ∃ u, t≤u+2 ∧ u≤t+2 ∧ B (i+1) u := by
    intro i t ht hb
    by_cases he : ∃ u, t≤u+2 ∧ u≤t+2 ∧ B (i+1) u
    · exact he
    · have allR : ∀ u, t≤u+2 → u≤t+2 → portGood lowF g q p u (i+1) := by
        intro u ha hu
        have hw := hNear t u ha hu
        have hmi : i+1<m u := by have z := hb.2;omega
        by_cases hg : portGood lowF g q p u (i+1)
        · exact hg
        · have fit : i+1+3≤m u := by
            by_cases hf : m u≤i+1+3
            · rcases hTail u (i+1) hmi hf with h | h
              · exact False.elim (hg h)
              · omega
            · omega
          exact False.elim (he ⟨u,ha,hu,hg,fit⟩)
      let s := t-2
      have hst : s+2=t := by dsimp [s];omega
      have fit : ∀ j, j≤4 → i<m (s+j) := by
        intro j hj
        have hw := hNear t (s+j) (by omega) (by omega)
        have z:=hb.2
        omega
      have e0 := localEdge s i (by simpa using fit 0 (by omega)) (allR s (by omega) (by omega))
      have e1 := localEdge (s+1) i (fit 1 (by omega)) (allR (s+1) (by omega) (by omega))
      have e2 := localEdge (s+2) i (fit 2 (by omega)) (allR (s+2) (by omega) (by omega))
      have e3 := localEdge (s+3) i (fit 3 (by omega)) (allR (s+3) (by omega) (by omega))
      have e4 := localEdge (s+4) i (fit 4 (by omega)) (allR (s+4) (by omega) (by omega))
      have g1 : g (s+1)= !g s := hClock s
      have g2 : g (s+2)=g s := by
        rw [show s+2=s+1+1 by omega,hClock,g1]
        simp
      have g3 : g (s+3)= !g s := by
        rw [show s+3=s+2+1 by omega,hClock,g2]
      have g4 : g (s+4)=g s := by
        rw [show s+4=s+3+1 by omega,hClock,g3]
        simp
      rw [g1] at e1
      rw [g2] at e2
      rw [g3] at e3
      rw [g4] at e4
      have good := five lowF (g s) _ _ _ _ _ e0 e1 e2 e3 e4 rfl rfl rfl rfl
      have hg := (edge_good_iff lowF (g s) _ _ _).mp good
      have hg' : portGood lowF g q p (s+2) i := by
        unfold portGood
        rw [g2]
        exact hg
      exact False.elim (hb.1 (hst ▸ hg'))

  let t0 := 2*M+6
  let t1 := if g t0 then t0 else t0+1
  have g1 : g t1=true := by
    dsimp [t1]
    cases hg:g t0
    · simp [hg,hClock,hg]
    · simp [hg]
  have ht1 : 2*M+6≤t1 := by dsimp [t1,t0];split <;> omega
  have hb : B 0 t1 := by
    refine ⟨?_,by simpa using hm3 t1⟩
    intro hgood
    have hx:=hgood.2
    unfold p at hx
    rw [hHead,g1] at hx
    cases lowF <;> simp [ports] at hx
  exact finite_cone m B M t1 hm (fun _ _ b=>b.2) hp ht1 hb

/-- The last three ordinary pairs strictly scalar imply the good-tail predicate.
The cut at their first member need not yet be good; hence the equality exception
at distance three in no_good_tail. -/
theorem scalar_tail_good (lowF : Bool) (m : Nat → Nat) (g : Nat → Bool)
    (q l h d : Nat → Nat → Nat)
    (hm3 : ∀ t, 3≤m t)
    (hbits : ∀ t i, l t i≤1 ∧ h t i≤1 ∧ d t i≤9)
    (hl : ∀ t i, i<m t → l t (i+1)=(q t i+l t i)/10)
    (hh : ∀ t i, i<m t → h t i=(q t i+h t (i+1))/10)
    (hd : ∀ t i, i<m t → d t (i+1)=if g t then (q t i+h t (i+1))%10 else 0)
    (hx : ∀ t i, i<m t → m t≤i+3 →
      q t i=if lowF= g t then 12 else 6) :
    ∀ t i, i<m t → m t≤i+3 →
      portGood lowF g q (code l h d) t i ∨ i+3=m t := by
  intro t i hi hm
  by_cases he : i+3=m t
  · exact Or.inr he
  left
  have hprev : 0<i := by have z:=hm3 t;omega
  have hix : i-1+1=i := by omega
  have h0:=hx t i hi hm
  have h1:=hx t (i-1) (by omega) (by omega)
  have hL:=hl t (i-1) (by omega)
  have hH:=hh t i hi
  have hD:=hd t (i-1) (by omega)
  rw [hix,h1] at hL hD
  rw [h0] at hH
  have b0:=hbits t (i-1)
  have b1:=hbits t i
  have b2:=hbits t (i+1)
  unfold portGood code
  cases hlf:lowF <;> cases hg:g t <;> simp [hlf,hg,ports] at *
  all_goals omega

/-- Permanent strict-FG scalar6/12 centered tail obstruction, assuming the
unchanged original local carry equations and actual paired-growth width facts.
The exterior is completely unrestricted and may grow/nonperiodically change. -/
theorem no_scalar_tail (m : Nat → Nat) (g : Nat → Bool)
    (q l h d : Nat → Nat → Nat) (lowF : Bool) (M : Nat)
    (hm : ∀ t, m t ≤ M + t/4 + 1)
    (hNear : ∀ a b, a ≤ b+2 → b ≤ a+2 → m a ≤ m b+1)
    (hm3 : ∀ t, 3 ≤ m t)
    (hClock : ∀ t, g (t+1) = !g t)
    (hq : ∀ t i, i<m t → q t i≤18)
    (hbits : ∀ t i, l t i≤1 ∧ h t i≤1 ∧ d t i≤9)
    (hl : ∀ t i, i<m t → l t (i+1)=(q t i+l t i)/10)
    (hh : ∀ t i, i<m t → h t i=(q t i+h t (i+1))/10)
    (hd : ∀ t i, i<m t → d t (i+1)=if g t then (q t i+h t (i+1))%10 else 0)
    (hFlat : ∀ t i, g t=false → d t i=0)
    (hEmit : ∀ t i, i<m t → q (t+1) i=(q t i+l t i)%10+
      (if g t then d t i else (q t i+h t (i+1))%10))
    (hHead : ∀ t, code l h d t 0 = if g t then 11 else 0)
    (hx : ∀ t i, i<m t → m t≤i+3 →
      q t i=if lowF= g t then 12 else 6) : False :=
  no_good_tail m g q l h d lowF M hm hNear hm3 hClock hq hbits hl hh hd hFlat
    hEmit hHead (scalar_tail_good lowF m g q l h d hm3 hbits hl hh hd hx)

#print axioms edge_mem
#print axioms no_good_tail
#print axioms scalar_tail_good
#print axioms no_scalar_tail
end Fusion196.ScalarPortCone
