import P196.Direct196Overflow.AZeroFollowerZero
import P196.Direct196Overflow.AZeroFollowerElevenExclusion
import P196.Direct196Overflow.AZeroTailMod11

/-!
SAME minimum-width follower-zero boundary. Existing all-m follower results
are reused; this file does not reclassify their four old tails.
The root-proposed extra-F-nine simplification was rejected: the two-step
central equations retain zero and nine. The actual earlier G zero cuts
distinguish those aliases. All statements remain source-only/uncompiled.
-/
namespace Direct196Overflow.AZeroThirteenSameHistory

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open ZeroGapBValue

set_option autoImplicit false
set_option Elab.async false

/-- The actual even/odd/odd center, including both genuine F aliases. -/
theorem two_step_center_alias
    (f e d : Nat → Nat) (k : Nat) (hk : 2 ≤ k)
    (hf : Admissible (2*k) f) (he : Admissible (2*k+1) e)
    (hcf : carry f (2*k) = 1) (hce : carry e (2*k+1) = 0)
    (hfprev : f (k-2) = 14) (heprev : e (k-2) = 10)
    (hfe : ∀ j, j < 2*k+1 → nextColumns f (2*k) j = e j)
    (hed : ∀ j, j < 2*k+1 → nextColumns e (2*k+1) j = d j)
    (hbinary : d k = 0 ∨ d k = 11) :
    (f (k-1) = 0 ∨ f (k-1) = 9) ∧
    e (k-1) = 5 ∧ e k = 0 ∧ d (k-1) = 11 ∧ d k = 0 := by
  have fcap := hf.2.2.1 (k-1) (by omega)
  have fbit := carry_bounded f (2*k) hf.2.2.1 (k-2) (by omega)
  have ebit := carry_bounded e (2*k+1) he.2.2.1 (k-2) (by omega)
  have fleft : carry f (k-1) = 1 := by
    have h : carry f ((k-2)+1) = 1 := by
      change (f (k-2) + carry f (k-2)) / 10 = 1
      rw [hfprev]
      omega
    simpa only [show k-2+1 = k-1 by omega] using h
  have eleft : carry e (k-1) = 1 := by
    have h : carry e ((k-2)+1) = 1 := by
      change (e (k-2) + carry e (k-2)) / 10 = 1
      rw [heprev]
      omega
    simpa only [show k-2+1 = k-1 by omega] using h
  have fmirror : f k = f (k-1) := by
    have h := hf.2.2.2.1 k (by omega)
    simpa only [show 2*k-1-k = k-1 by omega] using h
  have fmirrorPrev : f (k+1) = 14 := by
    have h := hf.2.2.2.1 (k+1) (by omega)
    rw [show 2*k-1-(k+1) = k-2 by omega,hfprev] at h
    exact h
  have fmid : carry f k = (f (k-1)+1)/10 := by
    have h : carry f ((k-1)+1) = (f (k-1)+1)/10 := by
      change (f (k-1)+carry f (k-1))/10 = _
      rw [fleft]
    simpa only [show k-1+1 = k by omega] using h
  have fright : carry f (k+1) =
      (f (k-1)+(f (k-1)+1)/10)/10 := by
    change (f k+carry f k)/10 = _
    rw [fmirror,fmid]
  have epair := folded_emission_overflow f (2*k) (k-1) (by omega) hcf
  rw [hfe (k-1) (by omega)] at epair
  simp only [show 2*k-(k-1) = k+1 by omega,extended,
    if_pos (show k+1 < 2*k by omega),output,
    fleft,fmirrorPrev,fright] at epair
  have ecenter := even_center_overflow f k hcf
  rw [hfe k (by omega)] at ecenter
  simp only [extended,if_pos (show k < 2*k by omega),
    output,fmirror,fmid] at ecenter
  have emid : carry e k = (e (k-1)+1)/10 := by
    have h : carry e ((k-1)+1) = (e (k-1)+1)/10 := by
      change (e (k-1)+carry e (k-1))/10 = _
      rw [eleft]
    simpa only [show k-1+1 = k by omega] using h
  have dcenter := odd_center_no_overflow e k hce
  rw [hed k (by omega),emid] at dcenter
  have aliases : f (k-1) = 0 ∨ f (k-1) = 9 := by
    rcases hbinary with hzero | heleven <;> omega
  have eFive : e (k-1) = 5 := by
    rcases aliases with hz | hn <;> omega
  have eZero : e k = 0 := by
    rcases aliases with hz | hn <;> omega
  have emidZero : carry e k = 0 := by rw [emid,eFive]
  have erightZero : carry e (k+1) = 0 := by
    change (e k+carry e k)/10 = 0
    rw [eZero,emidZero]
  have dpair := folded_emission_no_overflow e (2*k+1) (k-1)
    (by omega) he.2.2.2.1 hce
  rw [hed (k-1) (by omega)] at dpair
  simp only [show 2*k+1-1-(k-1) = k+1 by omega,
    eFive,eleft,erightZero,Nat.reduceAdd,Nat.reduceMod] at dpair
  refine ⟨aliases,eFive,eZero,dpair,?_⟩
  rw [eFive,eZero] at dcenter
  simpa only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.mul_zero] using dcenter

/-- The earlier G row is the same physical predecessor, with its actual
two zero cuts. The F-nine alias cannot close its even center. -/
theorem same_g_center_excludes_nine
    (g f : Nat → Nat) (k : Nat) (hk : 1 ≤ k)
    (hg : Admissible (2*k) g) (hcg : carry g (2*k) = 0)
    (hgf : ∀ j, j < 2*k → nextColumns g (2*k) j = f j)
    (hl : carry g (k-1) = 0) (hr : carry g (k+1) = 0)
    (hf : f (k-1) = 0 ∨ f (k-1) = 9) :
    f (k-1) = 0 ∧ g (k-1) = 0 ∧ carry g k = 0 := by
  have qcap := hg.2.2.1 (k-1) (by omega)
  have mirror : g k = g (k-1) := by
    have h := hg.2.2.2.1 k (by omega)
    simpa only [show 2*k-1-k = k-1 by omega] using h
  have mid : carry g k = g (k-1)/10 := by
    have h : carry g ((k-1)+1) = g (k-1)/10 := by
      change (g (k-1)+carry g (k-1))/10 = _
      rw [hl,Nat.add_zero]
    simpa only [show k-1+1 = k by omega] using h
  have back : carry g (k+1) = (g (k-1)+g (k-1)/10)/10 := by
    change (g k+carry g k)/10 = _
    rw [mirror,mid]
  have emission := folded_emission_no_overflow g (2*k) (k-1)
    (by omega) hg.2.2.2.1 hcg
  rw [hgf (k-1) (by omega)] at emission
  simp only [show 2*k-1-(k-1) = k by omega,hl,Nat.add_zero,mid] at emission
  have qzero : g (k-1) = 0 := by
    rcases hf with hz | hn <;> omega
  have fzero : f (k-1) = 0 := by
    rw [qzero] at emission
    simpa only [Nat.reduceDiv,Nat.reduceMod,Nat.reduceAdd] using emission
  exact ⟨fzero,qzero,by rw [mid,qzero]⟩

/-- The true odd H center follows from the same G zero pair and H's
already forced sixteen. All center and reflected carries are physical. -/
theorem same_h_center_zero
    (h g : Nat → Nat) (k : Nat) (hk : 3 ≤ k)
    (hh : Admissible (2*k-1) h) (hch : carry h (2*k-1) = 1)
    (hhg : ∀ j, j < 2*k → nextColumns h (2*k-1) j = g j)
    (hSixteen : h (k-3) = 16)
    (hLow : carry h (k-3) = 1) (gZero : g (k-1) = 0) :
    h (k-2) = 0 ∧ h (k-1) = 0 ∧
    carry h (k-1) = 0 ∧ carry h k = 0 := by
  have left : carry h (k-2) = 1 := by
    have a : carry h ((k-3)+1) = 1 := by
      change (h (k-3)+carry h (k-3))/10 = 1
      rw [hSixteen,hLow]
    simpa only [show k-3+1 = k-2 by omega] using a
  have cap := hh.2.2.1 (k-2) (by omega)
  have centerCap := hh.2.2.1 (k-1) (by omega)
  have centerEven := hh.2.2.2.2 (k-1) (by omega)
    (show k-1 = 2*k-1-1-(k-1) by omega)
  have mid : carry h (k-1) = (h (k-2)+1)/10 := by
    have a : carry h ((k-2)+1) = (h (k-2)+1)/10 := by
      change (h (k-2)+carry h (k-2))/10 = _
      rw [left]
    simpa only [show k-2+1 = k-1 by omega] using a
  have right : carry h k = (h (k-1)+(h (k-2)+1)/10)/10 := by
    have a : carry h ((k-1)+1) = (h (k-1)+(h (k-2)+1)/10)/10 := by
      change (h (k-1)+carry h (k-1))/10 = _
      rw [mid]
    simpa only [show k-1+1 = k by omega] using a
  have mirror : h k = h (k-2) := by
    have a := hh.2.2.2.1 k (by omega)
    simpa only [show 2*k-1-1-k = k-2 by omega] using a
  have emission := folded_emission_overflow h (2*k-1) (k-1)
    (by omega) hch
  rw [hhg (k-1) (by omega),gZero] at emission
  simp only [show 2*k-1-(k-1) = k by omega,extended,
    if_pos (show k < 2*k-1 by omega),output,mirror,mid,right] at emission
  have pairZero : h (k-2) = 0 := by omega
  have centerZero : h (k-1) = 0 := by omega
  exact ⟨pairZero,centerZero,by rw [mid,pairZero],
    by rw [right,pairZero,centerZero]⟩


/-- The next three declarations are literal private donors from
AZeroOddBoundary73e195; tail_values is literal AZeroFollowerZero405171. -/
private theorem canonical_step_columns
    (u K L : Nat) (f e : Nat → Nat)
    (hf : Canonical (orbit 196 u) f K)
    (he : Canonical (orbit 196 (u + 1)) e L) :
    ∀ i, i < L →
      nextColumns (columnSum f K) K i = columnSum e L i := by
  obtain ⟨g,hg,hrep⟩ := FoldedDecimal.representation_next
    (orbit 196 u) f (columnSum f K) K hf (fun _ _ => rfl)
  change Canonical (orbit 196 (u + 1)) g
    (nextWidth (columnSum f K) K) at hg
  obtain ⟨hW,hdigits⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique hg he
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

private theorem actual_paired_value_mod11 (t L : Nat) (d : Nat → Nat)
    (ht : 5 ≤ t) (hcan : Canonical (orbit 196 t) d L) :
    value (columnSum d L) L % 11 = 0 := by
  have hs := step_eq_word_value (orbit 196 t) d (columnSum d L) L
    hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) = value (columnSum d L) L at hs
  have hz := AstraModular.orbit_mod11_eq_zero_of_six_le 196 (t + 1)
    (by decide) (by omega)
  rw [hs] at hz
  exact hz

private theorem source_tail (r : Nat → Nat) (m a : Nat)
    (hp : wordPrefix r (m + 5) = ZeroGapA.source m a) :
    r (m + 3) = 5 ∧ r (m + 4) = a := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value r (m + 5)
      (ZeroGapA.source m a) hp (m + 3) (by omega)
    have he : (ZeroGapA.source m a).getD (m + 3) 0 = 5 := by
      change (List.replicate m 0 ++ [5,a]).getD m 0 = 5
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value r (m + 5)
      (ZeroGapA.source m a) hp (m + 4) (by omega)
    have he : (ZeroGapA.source m a).getD (m + 4) 0 = a := by
      change (List.replicate m 0 ++ [5,a]).getD (m + 1) 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

private theorem tail_values (q : Nat → Nat) (m a b : Nat)
    (hp : wordPrefix q (m + 5) =
      ZeroGapASecond.join [14,14,0] m 0 [a,b]) :
    q (m + 3) = a ∧ q (m + 4) = b := by
  constructor
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 3) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 3) 0 = a := by
      change (List.replicate m 0 ++ [a,b]).getD m 0 = a
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      simp
    exact hv.trans he
  · have hv := ZeroGapBWhole.prefix_value q (m + 5)
      (ZeroGapASecond.join [14,14,0] m 0 [a,b]) hp (m + 4) (by omega)
    have he : (ZeroGapASecond.join [14,14,0] m 0 [a,b]).getD (m + 4) 0 = b := by
      change (List.replicate m 0 ++ [a,b]).getD (m + 1) 0 = b
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
      rw [List.length_replicate,show m + 1 - m = 1 by omega] <;> simp
    exact hv.trans he

private theorem prefix_succ (q : Nat → Nat) (k : Nat) :
    wordPrefix q (k+1) = wordPrefix q k ++ [q k] := by
  simp only [wordPrefix_eq_range_map,List.range_succ,List.map_append,
    List.map_cons,List.map_nil]

/-- The complete reflected H word forced at this exact width. -/
def boundaryWord (m : Nat) : List Nat :=
  [16] ++ List.replicate (m+2) 9 ++ [16,0,0,0,16] ++
    List.replicate (m+2) 9 ++ [16]

private theorem boundary_complete_value (q : Nat → Nat) (m : Nat)
    (ha : Admissible (2*m+11) q)
    (hp : wordPrefix q (m+3) = [16] ++ List.replicate (m+2) 9)
    (hp16 : q (m+3) = 16) (hp0 : q (m+4) = 0) (hc0 : q (m+5) = 0) :
    value q (2*m+11) = wordValue (boundaryWord m) := by
  have pref : wordPrefix q (m+6) =
      [16] ++ List.replicate (m+2) 9 ++ [16,0,0] := by
    rw [show m+6 = ((m+3)+1)+1+1 by omega,
      prefix_succ,prefix_succ,prefix_succ]
    simpa only [show m+3+1 = m+4 by omega,
      show m+3+1+1 = m+5 by omega,hp,hp16,hp0,hc0,
      List.append_assoc,List.cons_append,List.nil_append]
  apply AZeroTailMod11.symmetric_prefix_value q (2*m+11) (m+6)
    (boundaryWord m)
    ([16] ++ List.replicate (m+2) 9 ++ [16,0,0])
    ([0,16] ++ List.replicate (m+2) 9 ++ [16]) ha (by omega)
  · simp only [boundaryWord,List.length_append,List.length_cons,
      List.length_nil,List.length_replicate]
    omega
  · simp only [List.length_append,List.length_cons,
      List.length_nil,List.length_replicate]
    omega
  · simp [boundaryWord,List.reverse_append,List.append_assoc]
  · simp [boundaryWord,List.append_assoc]
  · exact pref

/-- This consumes the existing late-orbit mod11 invariant on the SAME
complete H row. No digit-mass or general orbit invariant is reproved. -/
theorem boundary_word_mod_eleven_requires_even (m : Nat)
    (hz : wordValue (boundaryWord m) % 11 = 0) : m % 2 = 0 := by
  by_cases even : m % 2 = 0
  · exact even
  · have odd : (m+2) % 2 ≠ 0 := by omega
    have power := congrArg (fun n : Nat => n % 11)
      (AstraModular.ten_pow_mod99 (m+2))
    change (10^(m+2)%99)%11 =
      (if (m+2)%2=0 then 1 else 10)%11 at power
    rw [Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 99)] at power
    have powerTen : 10^(m+2)%11 = 10 := by
      simpa only [if_neg odd,Nat.reduceMod] using power
    have inner := congrArg (fun n : Nat => n % 11)
      (nine_prefix (m+2) [16])
    have cap : wordValue [16] = 16 := rfl
    rw [cap] at inner
    simp only [Nat.add_mod,Nat.mul_mod,powerTen,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] at inner
    have innerFour :
        wordValue (List.replicate (m+2) 9 ++ [16]) % 11 = 4 := by omega
    have middleSix :
        wordValue ([16,0,0,0,16] ++
          List.replicate (m+2) 9 ++ [16]) % 11 = 6 := by
      simp only [List.append_assoc,List.cons_append,List.nil_append,
        wordValue_cons,Nat.zero_add,Nat.add_mod,Nat.mul_mod,innerFour,
        Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd]
    have outer := congrArg (fun n : Nat => n % 11)
      (nine_prefix (m+2)
        ([16,0,0,0,16] ++ List.replicate (m+2) 9 ++ [16]))
    simp only [Nat.add_mod,Nat.mul_mod,powerTen,middleSix,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] at outer
    have outerThree :
        wordValue (List.replicate (m+2) 9 ++
          ([16,0,0,0,16] ++ List.replicate (m+2) 9 ++ [16])) % 11 = 3 := by omega
    have finalTwo : wordValue (boundaryWord m) % 11 = 2 := by
      simp only [boundaryWord,List.append_assoc,List.cons_append,
        List.nil_append,wordValue_cons,Nat.add_mod,Nat.mul_mod,outerThree,
        Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd]
    omega

/-- Every nontrivial field of the existing selected fourteen-tail
history is retained, at its original canonical clocks and widths. -/
def SelectedTailHistory (t m : Nat) (f g h : Nat → Nat) : Prop :=
  Canonical (orbit 196 (t-3)) g (2*m+12) ∧
  carry (columnSum g (2*m+12)) (2*m+12) = 0 ∧
  wordPrefix (columnSum g (2*m+12)) (m+3) =
    [7,7] ++ List.replicate (m+1) 0 ∧
  Canonical (orbit 196 (t-4)) h (2*m+11) ∧
  carry (columnSum h (2*m+11)) (2*m+11) = 1 ∧
  wordPrefix (columnSum h (2*m+11)) (m+3) =
    [16] ++ List.replicate (m+2) 9 ∧
  (∀ j, j < 2*m+12 → nextColumns (columnSum g (2*m+12)) (2*m+12) j =
    columnSum f (2*m+12) j) ∧
  (∀ j, j < 2*m+12 → nextColumns (columnSum h (2*m+11)) (2*m+11) j =
    columnSum g (2*m+12) j) ∧
  columnSum g (2*m+12) (m+3) = 7 ∧
  columnSum g (2*m+12) (m+4) = 7 ∧
  carry (columnSum g (2*m+12)) (m+3) = 0 ∧
  carry (columnSum g (2*m+12)) (m+4) = 0 ∧
  carry (columnSum g (2*m+12)) (m+5) = 0 ∧
  carry (columnSum g (2*m+12)) (2*m+12-(m+3)) = 0 ∧
  carry (columnSum g (2*m+12)) (2*m+12-1-(m+3)) = 0 ∧
  carry (columnSum g (2*m+12)) (2*m+12-1-(m+4)) = 0 ∧
  columnSum h (2*m+11) (m+2) = 9 ∧
  carry (columnSum h (2*m+11)) (m+3) = 1

def ThirteenBoundaryData (t m : Nat) (d e f : Nat → Nat) : Prop :=
  m % 2 = 0 ∧
  columnSum f (2*m+12) (m+5) = 0 ∧
  columnSum e (2*m+13) (m+5) = 5 ∧
  columnSum e (2*m+13) (m+6) = 0 ∧
  columnSum d (2*m+13) (m+5) = 11 ∧
  columnSum d (2*m+13) (m+6) = 0 ∧
  ∃ g h : Nat → Nat,
    SelectedTailHistory t m f g h ∧
    columnSum g (2*m+12) (m+5) = 0 ∧
    columnSum h (2*m+11) (m+3) = 16 ∧
    columnSum h (2*m+11) (m+4) = 0 ∧
    columnSum h (2*m+11) (m+5) = 0 ∧
    carry (columnSum h (2*m+11)) (m+5) = 0 ∧
    carry (columnSum h (2*m+11)) (m+6) = 0 ∧
    value (columnSum h (2*m+11)) (2*m+11) = wordValue (boundaryWord m) ∧
    value (columnSum h (2*m+11)) (2*m+11) % 11 = 0

/-- The given e/f are the actual selected predecessors. The old
four-tail theorem is invoked once; no independent inner bits are selected. -/
theorem actual_selected_thirteen_boundary
    (t m : Nat) (d e f : Nat → Nat) (ht : 105 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2*m+13))
    (he : Canonical (orbit 196 (t-1)) e (2*m+13))
    (hf : Canonical (orbit 196 (t-2)) f (2*m+12))
    (hce : carry (columnSum e (2*m+13)) (2*m+13) = 0)
    (hcf : carry (columnSum f (2*m+12)) (2*m+12) = 1)
    (hsource : wordPrefix (columnSum e (2*m+13)) (m+5) = ZeroGapA.source m 10)
    (hrow : wordPrefix (columnSum f (2*m+12)) (m+5) =
      ZeroGapASecond.join [14,14,0] m 0 [14,14])
    (hc : carry (columnSum d (2*m+13)) (2*m+13) = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    ThirteenBoundaryData t m d e f := by
  have hfe := canonical_step_columns (t-2) (2*m+12) (2*m+13) f e hf
    (by simpa only [show t-2+1 = t-1 by omega] using he)
  have hed := canonical_step_columns (t-1) (2*m+13) (2*m+13) e d he
    (by simpa only [show t-1+1 = t by omega] using hcan)
  have haf := NormalizationBridge.canonical_admissible _ _ _ hf
  have hae := NormalizationBridge.canonical_admissible _ _ _ he
  have hpalStep : Palindrome (step (value d (2*m+13))) := by
    rw [hcan.2.2.2]
    exact hpal
  have hbinary : ∀ j, j < 2*m+13 →
      columnSum d (2*m+13) j = 0 ∨ columnSum d (2*m+13) j = 11 :=
    ((step_palindrome_iff_overflow d (2*m+13)
      hcan.1 hcan.2.1 hcan.2.2.1 hc).mp hpalStep).2
  have fprev := (tail_values (columnSum f (2*m+12)) m 14 14 hrow).2
  have eprev := (source_tail (columnSum e (2*m+13)) m 10 hsource).2
  have kEven : 2*(m+6) = 2*m+12 := by omega
  have kOdd : 2*(m+6)+1 = 2*m+13 := by omega
  have km1 : m+6-1 = m+5 := by omega
  have km2 : m+6-2 = m+4 := by omega
  have km3 : m+6-3 = m+3 := by omega
  have center :=
    two_step_center_alias (columnSum f (2*m+12))
      (columnSum e (2*m+13)) (columnSum d (2*m+13)) (m+6) (by omega)
      (by simpa only [kEven] using haf)
      (by simpa only [kOdd] using hae)
      (by simpa only [kEven] using hcf)
      (by simpa only [kOdd] using hce)
      (by simpa only [km2] using fprev)
      (by simpa only [km2] using eprev)
      (by simpa only [kEven,kOdd] using hfe)
      (by simpa only [kOdd] using hed)
      (hbinary (m+6) (by omega))
  simp only [km1] at center
  obtain ⟨aliases,eFive,eZero,dEleven,dZero⟩ := center
  have old := AZeroFollowerZero.actual_tail_fourteens_history
    (t-2) (2*m+12) m 14 14 f (by omega) (by omega) hf hrow
    (Or.inr rfl) (Or.inr rfl)
  simp only [Nat.sub_sub,Nat.reduceAdd,
    show 2*m+12-1 = 2*m+11 by omega] at old
  obtain ⟨g,h,hg,hcg,hpg,hh,hch,hph,hgf,hhg,_a14,_b14,
    gSeven,gNextSeven,gLow,gNextLow,gInnerLow,
    gHigh,gNextHigh,gInnerHigh,hNine,hLow⟩ := old
  have hag := NormalizationBridge.canonical_admissible _ _ _ hg
  have hah := NormalizationBridge.canonical_admissible _ _ _ hh
  have gcenter := same_g_center_excludes_nine
    (columnSum g (2*m+12)) (columnSum f (2*m+12)) (m+6) (by omega)
    (by simpa only [kEven] using hag)
    (by simpa only [kEven] using hcg)
    (by simpa only [kEven] using hgf)
    (by simpa only [km1] using gInnerLow)
    (by simpa only [show 2*m+12-1-(m+4) = m+6+1 by omega]
      using gInnerHigh)
    (by simpa only [km1] using aliases)
  simp only [km1] at gcenter
  obtain ⟨fZero,gZero,gMidZero⟩ := gcenter
  have hSixteen : columnSum h (2*m+11) (m+3) = 16 := by
    have hs := AZeroEarlierSeven.overflow_seven_next_lower
      (columnSum h (2*m+11)) (2*m+11) (m+3) hah
      (by omega) (by omega) hch
      (by simpa only [show m+3-1 = m+2 by omega] using hNine)
      hLow ((hhg (m+3) (by omega)).trans gSeven)
    exact hs.1
  have kH : 2*(m+6)-1 = 2*m+11 := by omega
  have hcenter := same_h_center_zero
    (columnSum h (2*m+11)) (columnSum g (2*m+12)) (m+6) (by omega)
    (by simpa only [kH] using hah)
    (by simpa only [kH] using hch)
    (by simpa only [kEven,kH] using hhg)
    (by simpa only [km3] using hSixteen)
    (by simpa only [km3] using hLow)
    (by simpa only [km1] using gZero)
  simp only [km1,km2] at hcenter
  obtain ⟨hPairZero,hCenterZero,hLowZero,hHighZero⟩ := hcenter
  have valueZero := actual_paired_value_mod11 (t-4) (2*m+11) h (by omega) hh
  have complete := boundary_complete_value (columnSum h (2*m+11)) m
    hah hph hSixteen hPairZero hCenterZero
  have even : m % 2 = 0 :=
    boundary_word_mod_eleven_requires_even m (by rw [← complete]; exact valueZero)
  refine ⟨even,fZero,eFive,eZero,dEleven,dZero,g,h,?_,
    gZero,hSixteen,hPairZero,hCenterZero,hLowZero,hHighZero,complete,valueZero⟩
  exact ⟨hg,hcg,hpg,hh,hch,hph,hgf,hhg,gSeven,gNextSeven,
    gLow,gNextLow,gInnerLow,gHigh,gNextHigh,gInnerHigh,hNine,hLow⟩

/-- Retain the original all-time frontier first. The new condition applies
to any supplied SAME actual zero-follower tuple at the minimum width.
No old and new existential witnesses are identified or replaced. -/
theorem actual_first_hit_thirteen_refinement
    (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : carry (columnSum d L) L = 1)
    (hfirst : ∀ u, u ≤ t → ¬ Palindrome (orbit 196 u))
    (hpal : Palindrome (orbit 196 (t+1))) :
    AZeroFollowerElevenExclusion.ZeroFollowerFrontier t L d ∧
    (∀ (m : Nat) (e f : Nat → Nat), L = 2*m+13 →
      Canonical (orbit 196 (t-1)) e L →
      Canonical (orbit 196 (t-2)) f (L-1) →
      carry (columnSum e L) L = 0 →
      carry (columnSum f (L-1)) (L-1) = 1 →
      wordPrefix (columnSum e L) (m+5) = ZeroGapA.source m 10 →
      wordPrefix (columnSum f (L-1)) (m+5) =
        ZeroGapASecond.join [14,14,0] m 0 [14,14] →
      ThirteenBoundaryData t m d e f) := by
  have old := AZeroFollowerElevenExclusion.actual_first_hit_overflow_zero_follower_frontier
    t L d hcan hc hfirst hpal
  refine ⟨old,?_⟩
  intro m e f hwidth he hf hce hcf hsource hrow
  subst L
  have ht := FirstHitClock105.palindrome_successor_late t hpal
  have predWidth : 2*m+13-1 = 2*m+12 := by omega
  rw [predWidth] at hf hcf hrow
  exact actual_selected_thirteen_boundary t m d e f ht
    hcan he hf hce hcf hsource hrow hc hfirst hpal

end Direct196Overflow.AZeroThirteenSameHistory

#print axioms Direct196Overflow.AZeroThirteenSameHistory.two_step_center_alias
#print axioms Direct196Overflow.AZeroThirteenSameHistory.same_g_center_excludes_nine
#print axioms Direct196Overflow.AZeroThirteenSameHistory.same_h_center_zero

#print axioms Direct196Overflow.AZeroThirteenSameHistory.boundaryWord
#print axioms Direct196Overflow.AZeroThirteenSameHistory.boundary_word_mod_eleven_requires_even
#print axioms Direct196Overflow.AZeroThirteenSameHistory.SelectedTailHistory
#print axioms Direct196Overflow.AZeroThirteenSameHistory.ThirteenBoundaryData
#print axioms Direct196Overflow.AZeroThirteenSameHistory.actual_selected_thirteen_boundary
#print axioms Direct196Overflow.AZeroThirteenSameHistory.actual_first_hit_thirteen_refinement

/- Scope boundary: odd m is excluded only when the SAME selected follower-zero
   tuple has L = 2*m+13. Even m at that width and every larger width remain
   open. The unchanged whole frontier retains its B alternative; no new
   all-width descent, recurrence, or occurrence exclusion is claimed.
   Earlier provider qualifications remain historical, not newly admitted. -/
