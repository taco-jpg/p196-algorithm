import P196.InterfaceDynamics.Multiband.Exterior

/-! Finite paths retain every literal interface transition. Their ordinary
numeric interpretation and all global residues are derived, not assumed. -/

namespace PaperMultiBand

open Agent109

structure Config where
  first : Layer
  rest : List Layer
  center : Word

def Config.word (S : Config) : Word := source (S.first :: S.rest) S.center
def Config.Valid (S : Config) : Prop := ValidLayers (S.first :: S.rest) ∧ Bounded S.center
def Config.Step (S T : Config) : Prop :=
  LegalStep S.first S.rest S.center T.first T.rest T.center
def Config.clock (S : Config) : Nat := Agent2Exterior.overflow S.first.symbol S.first.block
def Config.weight (S : Config) : Nat → Int
  | 0 => exteriorWeight S.first S.rest S.center
  | j+1 => weightAt S.first.symbol S.rest S.center j

theorem Config.step_word (S T : Config) (hv : S.Valid) (h : S.Step T) :
    stepWord S.word = T.word := legal_stepWord _ _ _ _ _ _ hv.1 hv.2 h

theorem Config.step_width (S T : Config) (hv : S.Valid) (h : S.Step T) :
    T.word.length = S.word.length + S.clock := legal_width _ _ _ _ _ _ hv.1 hv.2 h

theorem Config.step_weights (S T : Config) (hv : S.Valid) (h : S.Step T) (j : Nat) :
    T.weight j % 9 = (2 * S.weight j) % 9 := by
  cases j with
  | zero => exact exterior_weight_step_mod _ _ _ _ _ _ hv.1 hv.2 h
  | succ j =>
    obtain ⟨u,k,_,hs,_,hi⟩ := h
    change weightAt T.first.symbol T.rest T.center j % 9 = _
    rw [hs]
    have hh := valid_tail S.first S.rest hv.1
    exact hi.weights_step hh.2 hv.2
      (actual_overflow_bit S.first.symbol S.first.block hh.1.1 hh.1.2.1) j

structure Path (S : Nat → Config) (m : Nat) : Prop where
  valid : ∀ t, t ≤ m → (S t).Valid
  steps : ∀ t, t < m → (S t).Step (S (t+1))

theorem Path.numeric {S : Nat → Config} {m : Nat} (h : Path S m)
    (n : Nat) (hn : pairWord n = (S 0).word) (t : Nat) (ht : t ≤ m) :
    pairWord (Lychrel196.orbit n t) = (S t).word := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    have hv := h.valid t (by omega)
    exact ordinary_legal_step _ _ _ _ _ _ _ hv.1 hv.2
      (h.steps t (by omega)) (ih (by omega))

def clockSum (S : Nat → Config) : Nat → Nat
  | 0 => 0
  | t+1 => clockSum S t + (S t).clock

theorem Path.width {S : Nat → Config} {m : Nat} (h : Path S m)
    (t : Nat) (ht : t ≤ m) :
    (S t).word.length = (S 0).word.length + clockSum S t := by
  induction t with
  | zero => simp [clockSum]
  | succ t ih =>
    rw [Config.step_width _ _ (h.valid t (by omega)) (h.steps t (by omega)),
      ih (by omega)]
    simp only [clockSum,Nat.add_assoc]

theorem six_doublings (z : Nat → Int) (t : Nat)
    (h : ∀ i, i < 6 → z (t+i+1) % 9 = (2 * z (t+i)) % 9) :
    z (t+6) % 9 = z t % 9 := by
  have h0 : z (t+1) % 9 = (2*z t) % 9 := h 0 (by decide)
  have h1 : z (t+2) % 9 = (2*z (t+1)) % 9 := h 1 (by decide)
  have h2 : z (t+3) % 9 = (2*z (t+2)) % 9 := h 2 (by decide)
  have h3 : z (t+4) % 9 = (2*z (t+3)) % 9 := h 3 (by decide)
  have h4 : z (t+5) % 9 = (2*z (t+4)) % 9 := h 4 (by decide)
  have h5 : z (t+6) % 9 = (2*z (t+5)) % 9 := h 5 (by decide)
  have double (x : Int) : (2*x)%9 = (2*(x%9))%9 := by omega
  rw [double,h0] at h1
  rw [double,h1] at h2
  rw [double,h2] at h3
  rw [double,h3] at h4
  rw [double,h4] at h5
  omega

theorem Path.weights_return {S : Nat → Config} {m : Nat} (h : Path S m)
    (hm : m % 6 = 0) (j : Nat) : (S m).weight j % 9 = (S 0).weight j % 9 := by
  have sixes (k : Nat) (hk : 6*k ≤ m) :
      (S (6*k)).weight j % 9 = (S 0).weight j % 9 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := six_doublings (fun t => (S t).weight j) (6*k) (by
        intro i hi
        exact Config.step_weights _ _ (h.valid (6*k+i) (by omega))
          (h.steps (6*k+i) (by omega)) j)
      have hh := ih (by omega)
      simpa only [Nat.mul_succ] using hs.trans hh
  have he : 6*(m/6)=m := by omega
  simpa only [he] using sixes (m/6) (by omega)

end PaperMultiBand

#print axioms PaperMultiBand.Path.numeric
#print axioms PaperMultiBand.Path.width
#print axioms PaperMultiBand.Path.weights_return
