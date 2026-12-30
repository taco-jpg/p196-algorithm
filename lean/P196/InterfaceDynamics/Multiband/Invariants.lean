import P196.InterfaceDynamics.Multiband.Units

/-! The literal normalized residues I_j and J of REPORT_215 equations15
and17. The finite inverse table only chooses residues modulo nine; the
charge and global-length identities come from the actual raw/trimmed step. -/

namespace PaperMultiBand

open Agent109

def inverse9 (d : Int) : Int :=
  ([0,1,5,0,7,2,0,4,8] : List Int).getD (d%9).toNat 0

theorem inverse_table (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 18)
    (hu : Nat.gcd ((a : Int)-b).natAbs 9=1) :
    (inverse9 ((a : Int)-b) * ((a : Int)-b))%9=1 ∧
    (inverse9 ((phase a : Int)-phase b) * ((phase a : Int)-phase b))%9=1 ∧
    (inverse9 ((phase a : Int)-phase b)*2)%9 = inverse9 ((a : Int)-b)%9 := by
  have table : ∀ a b : Fin 19, Nat.gcd ((a.val : Int)-b.val).natAbs 9=1 →
      (inverse9 ((a.val : Int)-b.val) * ((a.val : Int)-b.val))%9=1 ∧
      (inverse9 ((phase a.val : Int)-phase b.val) * ((phase a.val : Int)-phase b.val))%9=1 ∧
      (inverse9 ((phase a.val : Int)-phase b.val)*2)%9 = inverse9 ((a.val : Int)-b.val)%9 := by
    decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ hu

theorem phase_preserves_unit (a b : Nat) (ha : a ≤ 18) (hb : b ≤ 18)
    (hu : Nat.gcd ((a : Int)-b).natAbs 9=1) :
    Nat.gcd ((phase a : Int)-phase b).natAbs 9=1 := by
  have table : ∀ a b : Fin 19, Nat.gcd ((a.val : Int)-b.val).natAbs 9=1 →
      Nat.gcd ((phase a.val : Int)-phase b.val).natAbs 9=1 := by decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ hu

theorem CoreTrim.unit_differences {g a α : Nat} {C C' : Word} {ls ls' : List Layer}
    (h : CoreTrim g C C' a ls ls' α) (ha : a ≤ 18) (hl : ValidLayers ls)
    (hu : ∀ c ∈ PaperSuffixBudgets.differences a (labels ls), Nat.gcd c.natAbs 9=1) :
    ∀ c ∈ PaperSuffixBudgets.differences (phase a) (labels ls'), Nat.gcd c.natAbs 9=1 := by
  induction h with
  | center => simp [labels,PaperSuffixBudgets.differences]
  | layer a α β κ l l' ls ls' ht hs hn hi ih =>
    have hv := valid_tail l ls hl
    have hh := hu ((a : Int)-l.symbol) (by simp [labels,PaperSuffixBudgets.differences])
    have htail := ih hv.1.2.1 hv.2 (by
      intro c hc
      exact hu c (by simpa only [labels,List.map_cons,PaperSuffixBudgets.differences,List.mem_cons] using Or.inr hc))
    intro c hc
    simp only [labels,List.map_cons,PaperSuffixBudgets.differences,List.mem_cons,hs] at hc
    rcases hc with rfl | hc
    · exact phase_preserves_unit a l.symbol ha hv.1.2.1 hh
    · exact htail c hc

theorem Config.step_unit_charges (S T : Config) (hv : S.Valid) (h : S.Step T)
    (hu : PaperSuffixBudgets.UnitCharges S.labels) : PaperSuffixBudgets.UnitCharges T.labels := by
  have hh := valid_tail S.first S.rest hv.1
  have hu0 := hu (S.first.symbol : Int) (by
    simp [Config.labels,PaperMultiBand.labels,PaperSuffixBudgets.bandCharges])
  obtain ⟨j,k,_,hs,_,hi⟩ := h
  have htail := hi.unit_differences hh.1.2.1 hh.2 (by
    intro c hc
    exact hu c (by simpa only [Config.labels,PaperMultiBand.labels,List.map_cons,
      PaperSuffixBudgets.bandCharges,List.mem_cons] using Or.inr hc))
  intro c hc
  simp only [Config.labels,PaperMultiBand.labels,List.map_cons,PaperSuffixBudgets.bandCharges,List.mem_cons,hs] at hc
  rcases hc with rfl | hc
  · have he := phase_preserves_unit S.first.symbol 0 hh.1.2.1 (by omega) (by simpa using hu0)
    simpa only [show phase 0=0 by rfl,Int.sub_zero] using he
  · exact htail c hc

theorem Path.unit_charges {S : Nat → Config} {m : Nat} (h : Path S m)
    (hu : PaperSuffixBudgets.UnitCharges (S 0).labels) (t : Nat) (ht : t ≤ m) :
    PaperSuffixBudgets.UnitCharges (S t).labels := by
  induction t with
  | zero => exact hu
  | succ t ih =>
    exact Config.step_unit_charges _ _ (h.valid t (by omega))
      (h.steps t (by omega)) (ih (by omega))

theorem mul_residue_congr {a b c d : Int} (h : a%9=b%9) (h' : c%9=d%9) :
    (a*c)%9=(b*d)%9 := by rw [Int.mul_emod a c 9,Int.mul_emod b d 9,h,h']

theorem normalized_doubling (u v x y : Int)
    (hu : (v*2)%9=u%9) (hx : y%9=(2*x)%9) : (v*y)%9=(u*x)%9 := by
  calc
    (v*y)%9 = (v*(2*x))%9 := mul_residue_congr rfl hx
    _ = ((v*2)*x)%9 := by rw [Int.mul_assoc]
    _ = (u*x)%9 := mul_residue_congr hu rfl

theorem normalized_minus (u d Q H : Int) (hu : (u*d)%9=1) :
    (u*(Q-d*H))%9=(u*Q-H)%9 := by
  have hh : (u*(d*H))%9=H%9 := by
    rw [← Int.mul_assoc]
    have he := mul_residue_congr (a := u*d) (b := 1) (c := H) (d := H) hu rfl
    simpa only [Int.one_mul] using he
  rw [Int.mul_sub]
  rw [Int.sub_emod (u*Q) (u*(d*H)) 9,Int.sub_emod (u*Q) H 9,hh]

theorem normalized_plus (u s R L : Int) (hu : (u*s)%9=1) :
    (u*(2*R+s*L))%9=(2*u*R+L)%9 := by
  have hh : (u*(s*L))%9=L%9 := by
    rw [← Int.mul_assoc]
    have he := mul_residue_congr (a := u*s) (b := 1) (c := L) (d := L) hu rfl
    simpa only [Int.one_mul] using he
  have hm : u*(2*R)=2*u*R := by ac_rfl
  rw [Int.mul_add,hm]
  rw [Int.add_emod (2*u*R) (u*(s*L)) 9,Int.add_emod (2*u*R) L 9,hh]

def interiorInvariant (a : Nat) (l : Layer) (ls : List Layer) (C : Word) : Int :=
  (inverse9 ((a : Int)-l.symbol) * interfaceCharge a l.symbol l.block - span l ls C)%9

def outerInvariant (l : Layer) (ls : List Layer) (C : Word) : Int :=
  (2*inverse9 l.symbol * exteriorCharge l.symbol l.block +
    ((source (l :: ls) C).length : Int))%9

theorem interiorInvariant_weight (a : Nat) (l : Layer) (ls : List Layer) (C : Word)
    (hu : (inverse9 ((a : Int)-l.symbol) * ((a : Int)-l.symbol))%9=1) :
    interiorInvariant a l ls C =
      (inverse9 ((a : Int)-l.symbol)*interfaceWeight a l ls C)%9 :=
  (normalized_minus _ _ _ _ hu).symm

theorem outerInvariant_weight (l : Layer) (ls : List Layer) (C : Word)
    (hu : (inverse9 l.symbol * (l.symbol : Int))%9=1) :
    outerInvariant l ls C = (inverse9 l.symbol * exteriorWeight l ls C)%9 :=
  (normalized_plus _ _ _ _ hu).symm

theorem interior_invariant_step (g a α β κ : Nat) (l l' : Layer)
    (ls ls' : List Layer) (C C' : Word) (ha : a ≤ 18)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (hg : g ≤ 1)
    (hu : Nat.gcd ((a : Int)-l.symbol).natAbs 9=1)
    (ht : rawInterior a l.symbol l.block g =
      List.replicate α (phase a) ++ l'.block ++ List.replicate β (phase l.symbol))
    (hs : l'.symbol = phase l.symbol)
    (hn : l'.extra + 2 = l.extra + g + β + κ)
    (hi : CoreTrim g C C' l.symbol ls ls' κ) :
    interiorInvariant (phase a) l' ls' C' = interiorInvariant a l ls C := by
  have hb := (valid_tail l ls hl).1.2.1
  have hv := inverse_table a l.symbol ha hb hu
  rw [interiorInvariant_weight _ _ _ _ (by simpa only [hs] using hv.2.1),
    interiorInvariant_weight _ _ _ _ hv.1,hs]
  exact normalized_doubling _ _ _ _ hv.2.2
    (interface_weight_step_mod g a α β κ l l' ls ls' C C' hl hC hg ht hs hn hi)

theorem outer_invariant_step (l : Layer) (ls : List Layer) (C : Word)
    (l' : Layer) (ls' : List Layer) (C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (h : LegalStep l ls C l' ls' C')
    (hu : Nat.gcd l.symbol 9=1) : outerInvariant l' ls' C' = outerInvariant l ls C := by
  have hb := (valid_tail l ls hl).1.2.1
  have hv := inverse_table l.symbol 0 hb (by omega) (by simpa using hu)
  simp only [show phase 0=0 by rfl,Int.sub_zero] at hv
  have hstep := exterior_weight_step_mod l ls C l' ls' C' hl hC h
  obtain ⟨j,k,_,hs,_,_⟩ := h
  rw [outerInvariant_weight _ _ _ (by simpa only [hs] using hv.2.1),
    outerInvariant_weight _ _ _ hv.1,hs]
  exact normalized_doubling _ _ _ _ hv.2.2 hstep

end PaperMultiBand

#print axioms PaperMultiBand.inverse_table
#print axioms PaperMultiBand.phase_preserves_unit
#print axioms PaperMultiBand.Path.unit_charges
#print axioms PaperMultiBand.interior_invariant_step
#print axioms PaperMultiBand.outer_invariant_step
