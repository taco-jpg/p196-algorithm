import P196.OriginalMotifScalarSpacedThreeReturn

/-! SOURCE_ONLY_UNCOMPILED. Remove the distinguished clock phase from
the FFG obstruction using the same original finite returned cap path. -/
namespace P196.OriginalMotifScalarThreeWindowObstruction
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarSpacedThreeReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

theorem three_window_phase (f : Nat → Nat)
    (hwin : ∀ t, f t+f (t+1)+f (t+2)=1) :
    ∃ b, b<3 ∧ ∀ t, f (t+b)=(if t%3=2 then 1 else 0) := by
  have hp3 : ∀ t, f (t+3)=f t := by
    intro t
    have h0 := hwin t
    have h1 := hwin (t+1)
    have e1 : t+1+1=t+2 := by omega
    have e2 : t+1+2=t+3 := by omega
    rw [e1,e2] at h1
    omega
  have hmod : ∀ t, f t=f (t%3) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      by_cases ht : t<3
      · rw [Nat.mod_eq_of_lt ht]
      · have hlt : t-3<t := by omega
        calc
          f t=f (t-3+3) := congrArg f (by omega)
          _=f (t-3) := hp3 (t-3)
          _=f ((t-3)%3) := ih (t-3) hlt
          _=f (t%3) := congrArg f (by omega)
  have hrem : ∀ t, t%3=0 ∨ t%3=1 ∨ t%3=2 := by
    intro t
    have hm := Nat.mod_lt t (by decide : 0<3)
    omega
  have hsum : f 0+f 1+f 2=1 := by simpa using hwin 0
  have hcases :
      (f 0=1 ∧ f 1=0 ∧ f 2=0) ∨
      (f 0=0 ∧ f 1=1 ∧ f 2=0) ∨
      (f 0=0 ∧ f 1=0 ∧ f 2=1) := by omega
  rcases hcases with ⟨h0,h1,h2⟩|⟨h0,h1,h2⟩|⟨h0,h1,h2⟩
  · refine ⟨1,by decide,?_⟩
    intro t
    rw [hmod (t+1)]
    rcases hrem t with r|r|r
    · have hr : (t+1)%3=1 := by omega
      simp [hr,h1,r]
    · have hr : (t+1)%3=2 := by omega
      simp [hr,h2,r]
    · have hr : (t+1)%3=0 := by omega
      simp [hr,h0,r]
  · refine ⟨2,by decide,?_⟩
    intro t
    rw [hmod (t+2)]
    rcases hrem t with r|r|r
    · have hr : (t+2)%3=2 := by omega
      simp [hr,h2,r]
    · have hr : (t+2)%3=0 := by omega
      simp [hr,h0,r]
    · have hr : (t+2)%3=1 := by omega
      simp [hr,h1,r]
  · refine ⟨0,by decide,?_⟩
    intro t
    rw [Nat.add_zero,hmod t]
    rcases hrem t with r|r|r <;> simp [r,h0,h1,h2]

theorem scalar_legal_return_not_three_windows
    (S p : Nat) (hS : 0<S) (hp : 0<p)
    (x y d g : Nat → Nat)
    (h : ∀ t, t<p → LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0)
    (hclock : ∀ t, t<p →
      g t+g ((t+1)%p)+g ((t+2)%p)=1) : False := by
  have he := P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_periodic
    S p x y d g hp h hx hy hd
  let f := fun t => g (t%p)
  have hf : ∀ t, f t+f (t+1)+f (t+2)=1 := by
    intro t
    have hc := hclock (t%p) (Nat.mod_lt _ hp)
    have hm (c : Nat) : (t%p+c)%p=(t+c)%p := by
      rw [Nat.add_mod t c p,Nat.add_mod (t%p) c p,Nat.mod_mod]
    change g (t%p)+g ((t+1)%p)+g ((t+2)%p)=1
    simpa only [hm 1,hm 2] using hc
  obtain ⟨b,hb,hphase⟩ := three_window_phase f hf
  apply spaced_three_legal_return_impossible S p hS hp
    (fun t => x ((t+b)%p)) (fun t => y ((t+b)%p))
    (fun t => d ((t+b)%p)) (fun t => g ((t+b)%p))
  · intro t
    have hi : t+b+1=t+1+b := by omega
    simpa only [hi] using he (t+b)
  · exact hphase
  · simp [Nat.add_mod,Nat.mul_mod]
  · simp [Nat.add_mod,Nat.mul_mod]
  · simp [Nat.add_mod,Nat.mul_mod]

#print axioms three_window_phase
#print axioms scalar_legal_return_not_three_windows
end P196.OriginalMotifScalarThreeWindowObstruction
