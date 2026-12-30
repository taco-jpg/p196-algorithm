import P196.InterfaceDynamics.Multiband.Paths
import P196.RunLengthDynamics.SuffixBudgets.SignedGains

/-! Closed finite-block/label returns and the signed suffix congruences.
Every congruence is deduced from the actual legal path, including nonunit
adjacent differences and arbitrarily many inner interfaces. -/

namespace PaperMultiBand

open Agent109

inductive ReturnLayers : List Layer → List Layer → List Int → Prop where
  | nil : ReturnLayers [] [] []
  | cons (l l' : Layer) (g : Int) (ls ls' : List Layer) (gs : List Int)
      (block : l'.block = l.block) (symbol : l'.symbol = l.symbol)
      (gain : (l'.extra : Int) = (l.extra : Int) + g)
      (inner : ReturnLayers ls ls' gs) :
      ReturnLayers (l :: ls) (l' :: ls') (g :: gs)

def labels (ls : List Layer) : List Int := ls.map (fun l => (l.symbol : Int))

theorem ReturnLayers.length {ls ls' : List Layer} {gs : List Int}
    (h : ReturnLayers ls ls' gs) (C : Word) :
    ((source ls' C).length : Int) = ((source ls C).length : Int) + 2 * gs.sum := by
  induction h with
  | nil => simp [source]
  | cons l l' g ls ls' gs hb hs hg hi ih =>
    simp only [source,wrap_length,Int.natCast_add,Int.natCast_mul,
      List.sum_cons,hb,ih]
    omega

theorem ReturnLayers.count {ls ls' : List Layer} {gs : List Int}
    (h : ReturnLayers ls ls' gs) : ls'.length = ls.length ∧ gs.length = ls.length := by
  induction h with
  | nil => simp
  | cons _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

def Residues : List Int → List Int → Prop
  | [],[] => True
  | a :: as,g :: gs => (a * (g + gs.sum)) % 9 = 0 ∧ Residues as gs
  | _,_ => False

theorem returned_interface_weight (a : Nat) (l l' : Layer) (g : Int)
    (ls ls' : List Layer) (gs : List Int) (C : Word)
    (hb : l'.block = l.block) (hs : l'.symbol = l.symbol)
    (hg : (l'.extra : Int) = (l.extra : Int) + g)
    (hi : ReturnLayers ls ls' gs) :
    interfaceWeight a l' ls' C = interfaceWeight a l ls C -
      2 * (((a : Int) - l.symbol) * (g + gs.sum)) := by
  have hw := (ReturnLayers.cons l l' g ls ls' gs hb hs hg hi).length C
  have hspan : span l' ls' C = span l ls C + 2 * (g + gs.sum) := by
    simp only [List.sum_cons] at hw
    unfold span
    rw [hb,hw]
    omega
  simp only [interfaceWeight,hb,hs,hspan]
  rw [Int.mul_add]
  have he : ((a : Int) - l.symbol) * (2 * (g + gs.sum)) =
      2 * (((a : Int) - l.symbol) * (g + gs.sum)) := by ac_rfl
  rw [he]
  omega

theorem ReturnLayers.interior_residues {ls ls' : List Layer} {gs : List Int}
    (h : ReturnLayers ls ls' gs) (a : Nat) (C : Word)
    (hw : ∀ j, weightAt a ls' C j % 9 = weightAt a ls C j % 9) :
    Residues (PaperSuffixBudgets.differences a (labels ls)) gs := by
  induction h generalizing a with
  | nil => trivial
  | cons l l' g ls ls' gs hb hs hg hi ih =>
    change (((a : Int) - l.symbol) * (g + gs.sum)) % 9 = 0 ∧ _
    refine ⟨?_,?_⟩
    · have he := hw 0
      change interfaceWeight a l' ls' C % 9 = interfaceWeight a l ls C % 9 at he
      rw [returned_interface_weight a l l' g ls ls' gs C hb hs hg hi] at he
      omega
    · apply ih l.symbol
      intro j
      have he := hw (j+1)
      simpa only [weightAt,hs] using he

def Config.labels (S : Config) : List Int := PaperMultiBand.labels (S.first :: S.rest)

def ClosedReturn (S T : Config) (gs : List Int) : Prop :=
  T.center = S.center ∧ ReturnLayers (S.first :: S.rest) (T.first :: T.rest) gs

theorem closed_width (S T : Config) (gs : List Int) (h : ClosedReturn S T gs) :
    (T.word.length : Int) = (S.word.length : Int) + 2 * gs.sum := by
  change ((source (T.first :: T.rest) T.center).length : Int) = _
  rw [h.1]
  exact h.2.length S.center

theorem closed_residues (S T : Config) (gs : List Int) (h : ClosedReturn S T gs)
    (hw : ∀ j, T.weight j % 9 = S.weight j % 9) :
    Residues (PaperSuffixBudgets.bandCharges S.labels) gs := by
  obtain ⟨hc,hr⟩ := h
  cases hr with
  | cons l l' g ls ls' gs hb hs hg hi =>
    change ((S.first.symbol : Int) * (g + gs.sum)) % 9 = 0 ∧ _
    refine ⟨?_,?_⟩
    · have he := hw 0
      have hl := (ReturnLayers.cons _ _ g _ _ gs hb hs hg hi).length S.center
      change exteriorWeight T.first T.rest T.center % 9 =
        exteriorWeight S.first S.rest S.center % 9 at he
      simp only [exteriorWeight,hc,hb,hs,List.sum_cons] at he hl
      rw [hl] at he
      have diff :
          2 * exteriorCharge S.first.symbol S.first.block +
            (S.first.symbol : Int) *
              (((source (S.first :: S.rest) S.center).length : Int) + 2 * (g + gs.sum)) =
          exteriorWeight S.first S.rest S.center +
            2 * ((S.first.symbol : Int) * (g + gs.sum)) := by
        simp only [exteriorWeight,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
        omega
      rw [diff] at he
      change (exteriorWeight S.first S.rest S.center +
        2 * ((S.first.symbol : Int) * (g + gs.sum))) % 9 =
        exteriorWeight S.first S.rest S.center % 9 at he
      omega
    · apply hi.interior_residues S.first.symbol S.center
      intro j
      have he := hw (j+1)
      simpa only [Config.weight,hc,hs] using he

theorem Path.suffix_residues {S : Nat → Config} {m : Nat} (h : Path S m)
    (hm : m % 6 = 0) (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) :
    Residues (PaperSuffixBudgets.bandCharges (S 0).labels) gs :=
  closed_residues _ _ gs hr (fun j => h.weights_return hm j)

theorem Path.overflow_gain {S : Nat → Config} {m : Nat} (h : Path S m)
    (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs) :
    (clockSum S m : Int) = 2 * gs.sum := by
  have hl := h.width m (Nat.le_refl m)
  have hc := closed_width _ _ gs hr
  omega

theorem residues_positive (cs gs : List Int) (h : Residues cs gs)
    (hp : ∀ g ∈ gs, 0 < g) : PaperSuffixBudgets.SignedChargeFeasible cs gs := by
  induction cs generalizing gs with
  | nil => cases gs <;> simp_all [Residues,PaperSuffixBudgets.SignedChargeFeasible]
  | cons a as ih => cases gs with
    | nil => exact False.elim h
    | cons g gs =>
      exact ⟨hp g (by simp),h.1,ih gs h.2 (fun t ht => hp t (by simp [ht]))⟩

theorem Path.positive_charge_feasible {S : Nat → Config} {m : Nat} (h : Path S m)
    (hm : m % 6 = 0) (gs : List Int) (hr : ClosedReturn (S 0) (S m) gs)
    (hp : ∀ g ∈ gs, 0 < g) :
    PaperSuffixBudgets.SignedChargeFeasible (PaperSuffixBudgets.bandCharges (S 0).labels) gs :=
  residues_positive _ _ (h.suffix_residues hm gs hr) hp

end PaperMultiBand

#print axioms PaperMultiBand.Path.suffix_residues
#print axioms PaperMultiBand.Path.overflow_gain
#print axioms PaperMultiBand.Path.positive_charge_feasible
