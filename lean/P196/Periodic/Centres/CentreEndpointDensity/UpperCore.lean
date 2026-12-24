import P196.Periodic.Centres.CentreEndpointDensity.UpperCertificate

namespace CentreEndpointDensity.UpperCore

theorem block_lag (x L C Y : Nat) :
    block x L C Y =
      ((block x L C 0).1, ⟨L,(block x L C 0).2.1.high,Y⟩,
        (block x L C 0).2.2 + Y) := by
  simp [block]

theorem finite_inverse :
    ∀ e ∈ graph, ∀ x ∈ List.range 19, ∀ L ∈ List.range 16,
      ∀ Y ∈ List.range 10,
      let z := block x L e.2.1.high Y
      z.1 = e.2.1 →
      rank e.1 x ≤ rank e.2.2 z.2.2 ∧
        (rank e.1 x = rank e.2.2 z.2.2 →
          Allowed (decode e.1 x) z.2.1 (decode e.2.2 z.2.2)) := by
  intro e he x hx L hL Y hY
  rw [block_lag]
  exact fun h => finite_inverse_base e he x hx L hL h Y hY

theorem inverse_step (u v x y : Nat) (parent child : Label)
    (he : Allowed u child v) (hx : x < 19) (hL : parent.low < 16)
    (hY : parent.lag < 10)
    (hb : block x parent.low child.high parent.lag = (child,parent,y)) :
    rank u x ≤ rank v y ∧
      (rank u x = rank v y → Allowed (decode u x) parent (decode v y)) := by
  have h := finite_inverse (u,child,v) he x (List.mem_range.mpr hx)
    parent.low (List.mem_range.mpr hL) parent.lag (List.mem_range.mpr hY)
  simp only [hb] at h
  exact h True.intro

/-- A monotone potential is constant around a finite closed temporal walk. -/
theorem cyclic_rank (r : Nat) (f : Nat → Nat)
    (hs : ∀ j, j < r → f j ≤ f (j+1)) (hc : f r = f 0)
    (j : Nat) (hj : j < r) : f j = f (j+1) := by
  have hm (a b : Nat) (hab : a ≤ b) (hbr : b ≤ r) : f a ≤ f b := by
    induction b generalizing a with
    | zero =>
      have : a = 0 := by omega
      subst a
      exact Nat.le_refl _
    | succ b ih =>
      by_cases hh : a ≤ b
      · exact Nat.le_trans (ih a hh (by omega)) (hs b (by omega))
      · have : a = b+1 := by omega
        subst a
        exact Nat.le_refl _
  have h0 := hm 0 j (by omega) (by omega)
  have hr := hm (j+1) r (by omega) (Nat.le_refl _)
  have hstep := hs j hj
  omega

/-- The proposed graph is closed under an exact periodic predecessor column,
for every positive repetition count. No temporal or spatial cutoff occurs. -/
theorem predecessor_closed (r : Nat) (q x : Nat → Nat)
    (parent child : Nat → Label)
    (hq : q r = q 0) (hxclose : x r = x 0)
    (he : ∀ j, j < r → Allowed (q j) (child j) (q (j+1)))
    (hx : ∀ j, j < r → x j < 19)
    (hL : ∀ j, j < r → (parent j).low < 16)
    (hY : ∀ j, j < r → (parent j).lag < 10)
    (hb : ∀ j, j < r →
      block (x j) (parent j).low (child j).high (parent j).lag =
        (child j,parent j,x (j+1))) :
    ∃ q' : Nat → Nat, q' r = q' 0 ∧ ∀ j, j < r → Allowed (q' j) (parent j) (q' (j+1)) := by
  have hstep (j : Nat) (hj : j < r) := inverse_step (q j) (q (j+1))
    (x j) (x (j+1)) (parent j) (child j) (he j hj) (hx j hj) (hL j hj)
    (hY j hj) (hb j hj)
  have hclose : rank (q r) (x r) = rank (q 0) (x 0) := by rw [hq,hxclose]
  refine ⟨fun j => decode (q j) (x j), by dsimp only; rw [hq,hxclose], ?_⟩
  intro j hj
  exact (hstep j hj).2 (cyclic_rank r (fun j => rank (q j) (x j))
    (fun j hj => (hstep j hj).1) hclose j hj)

theorem target_contained : Allowed 3 ⟨10,10,3⟩ 3 := by decide

theorem root_excluded : ∀ e ∈ graph, e.2.1.high ≠ 8 := by decide

theorem complemented_root_excluded : ∀ e ∈ graph, e.2.1.high ≠ 7 := by decide

theorem no_root_walk (r : Nat) (hr : 0 < r) (q : Nat → Nat)
    (he : ∀ j, j < r → Allowed (q j) ⟨0,8,1⟩ (q (j+1))) : False := by
  exact root_excluded (q 0,⟨0,8,1⟩,q 1) (he 0 hr) rfl

def Readable (r : Nat) (s : Nat → Label) : Prop :=
  ∃ q : Nat → Nat, q r=q 0 ∧ ∀ j, j<r → Allowed (q j) (s j) (q (j+1))

/-- A finite exterior of any width cannot join either canonical root to the
uniform two-cycle cut. Only the coefficient seam is required at the last time. -/
theorem spatial_exclusion (r W : Nat) (x : Nat → Nat → Nat)
    (s : Nat → Nat → Label) (hr : 0<r)
    (hclose : ∀ i, i<W → x i r=x i 0)
    (hx : ∀ i, i<W → ∀ j, j<r → x i j<19)
    (hL : ∀ i, i<W → ∀ j, j<r → (s i j).low<16)
    (hY : ∀ i, i<W → ∀ j, j<r → (s i j).lag<10)
    (hb : ∀ i, i<W → ∀ j, j<r →
      block (x i j) (s i j).low (s (i+1) j).high (s i j).lag =
        (s (i+1) j,s i j,x i (j+1)))
    (hroot : (s 0 0).high=7 ∨ (s 0 0).high=8)
    (htarget : ∀ j, j<r → s W j=⟨10,10,3⟩) : False := by
  have hlast : Readable r (s W) := by
    refine ⟨fun _ => 3,rfl,?_⟩
    intro j hj
    rw [htarget j hj]
    exact target_contained
  have hread : ∀ n, n≤W → Readable r (s (W-n)) := by
    intro n
    induction n with
    | zero => intro _; simpa only [Nat.sub_zero] using hlast
    | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have hind : W-n=(W-(n+1))+1 := by omega
      rw [hind] at hp
      obtain ⟨q,hq,he⟩ := hp
      exact predecessor_closed r q (x (W-(n+1))) (s (W-(n+1))) (s ((W-(n+1))+1))
        hq (hclose _ (by omega)) he (hx _ (by omega)) (hL _ (by omega))
        (hY _ (by omega)) (hb _ (by omega))
  obtain ⟨q,_,he⟩ := hread W (Nat.le_refl _)
  have hedge := he 0 hr
  simp only [Nat.sub_self] at hedge
  rcases hroot with hroot | hroot
  · exact complemented_root_excluded (q 0,s 0 0,q 1) hedge hroot
  · exact root_excluded (q 0,s 0 0,q 1) hedge hroot

end CentreEndpointDensity.UpperCore
