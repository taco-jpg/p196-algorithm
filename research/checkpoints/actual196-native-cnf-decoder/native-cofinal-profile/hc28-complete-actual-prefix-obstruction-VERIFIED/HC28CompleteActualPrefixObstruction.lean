import HC28AllActualPrefixObstruction
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal DecimalDigits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

/-- Exact finite remainder after the separately proved all-time
    width-tail exclusion. All 61 transitions checked by kernel. -/
def gc28EarlyNumbers : List Nat := [196,887,1675,7436,13783,52514,94039,187088,1067869,10755470,18211171,35322452,60744805,111589511,227574622,454050344,897100798,1794102596,8746117567,16403234045,70446464506,130992928913,450822227944,900544455998,1800098901007,8801197801088,17602285712176,84724043932847,159547977975595,755127757721546,1400255515443103,4413700670963144,8827391431036288,17653692772973576,85191620502609247,159482241005228405,664304741147513356,1317620482294916822,3603815405135183953,7197630720180367016,13305261530450734933,47248966933966985264,93507933867933969538,177104867844767940077,947154635293536341848,1795298270686072793597,9749270977546801719568,18408442064004592449047,92502871604050616929528,175095833209091234750057,925153265399993573340628,1751196640799987135692157,9264161958699957602603728,17537224026299926194218357,92918473189299188236491928,175837936477498486373973857,934217310162393261013712428,1758434620324786522027424867,9442681822581660752291773438,17786453745152322604573635887,96640091285774647759309104658,182280281681549295517528109327]
def gc28EarlyLengths : List Nat := [3,3,4,4,5,5,5,6,7,8,8,8,8,9,9,9,9,10,10,11,11,12,12,12,13,13,14,14,15,15,16,16,16,17,17,18,18,19,19,19,20,20,20,21,21,22,22,23,23,24,24,25,25,26,26,27,27,28,28,29,29,30]
def gc28EarlyN (t : Nat) : Nat := gc28EarlyNumbers.getD t 0
def gc28EarlyL (t : Nat) : Nat := gc28EarlyLengths.getD t 0
def gc28EarlyDigits (t i : Nat) : Nat := (gc28EarlyN t/10^i)%10

theorem gc28Early_step_check : ∀ i : Fin 61,
    Lychrel196.step (gc28EarlyN i.val)=gc28EarlyN (i.val+1) := by decide +kernel

theorem gc28Early_orbit_exact (t : Nat) (ht : t≤61) :
    Lychrel196.orbit 196 t=gc28EarlyN t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Lychrel196.orbit,ih (by omega)]
    exact gc28Early_step_check ⟨t,by omega⟩

theorem gc28Early_canonical_check : ∀ i : Fin 62,
    0<gc28EarlyL i.val ∧ 0<gc28EarlyDigits i.val (gc28EarlyL i.val-1) ∧
    value (gc28EarlyDigits i.val) (gc28EarlyL i.val)=gc28EarlyN i.val := by decide +kernel

theorem gc28Early_actual_word (t : Nat) (ht : t≤61) :
    actualWord t=foldPrefix (gc28EarlyL t) (columnSum (gc28EarlyDigits t) (gc28EarlyL t)) := by
  apply actualWord_of_canonical_iterate
  rw [gc28Early_orbit_exact t ht]
  obtain ⟨hL,htop,hvalue⟩ := gc28Early_canonical_check ⟨t,by omega⟩
  refine ⟨hL,?_,htop,hvalue⟩
  intro i _
  exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))

theorem gc28Early_prefix_check : ∀ i : Fin 61, ∀ b : Fin 4,
    (foldPrefix (gc28EarlyL i.val) (columnSum (gc28EarlyDigits i.val) (gc28EarlyL i.val))).pairs.take 6
      ≠[6,14,14,10,14+b.val,10] := by decide +kernel

theorem gc28_actual_width61 : (actualWord 61).pairs.length=15 := by
  rw [gc28Early_actual_word 61 (by decide)]
  decide +kernel

/-- Complete ACTUAL all-time nonoccurrence, combining the already
    proved arbitrary-width inverse exhaustion with a fully exact
    finite early remainder. No cutoff hypothesis remains. -/
theorem gc28_actual_any_prefix_impossible (t : Nat) (b : Fin 4) (r : List Nat) :
    (actualWord t).pairs≠[6,14,14,10,14+b.val,10]++r := by
  by_cases ht : t<61
  · intro h
    have hh := congrArg (List.take 6) h
    have htake : ([6,14,14,10,14+b.val,10]++r).take 6=[6,14,14,10,14+b.val,10] := by
      rw [List.take_append_of_le_length (by simp)]
      rfl
    rw [htake,gc28Early_actual_word t (by omega)] at hh
    exact gc28Early_prefix_check ⟨t,ht⟩ b hh
  · have hw := actual_pairs_width_mono 61 t (by omega)
    rw [gc28_actual_width61] at hw
    exact gc28_actual_large_prefix_impossible t hw b r

theorem gc28_actual_any_family_impossible (t : Nat)
    (b : Fin 4) (bs : List (Fin 4)) (r : List Nat) :
    (actualWord t).pairs≠gc28Prefix (b::bs)++r := by
  intro hp
  have hp' : (actualWord t).pairs=[6,14,14,10,14+b.val,10]++(gc28Body bs++r) := by rw [hp]; rfl
  exact gc28_actual_any_prefix_impossible t b _ hp'

#print axioms gc28EarlyNumbers
#print axioms gc28EarlyLengths
#print axioms gc28EarlyN
#print axioms gc28EarlyL
#print axioms gc28EarlyDigits
#print axioms gc28Early_step_check
#print axioms gc28Early_orbit_exact
#print axioms gc28Early_canonical_check
#print axioms gc28Early_actual_word
#print axioms gc28Early_prefix_check
#print axioms gc28_actual_width61
#print axioms gc28_actual_any_prefix_impossible
#print axioms gc28_actual_any_family_impossible
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
