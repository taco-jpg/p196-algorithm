from pathlib import Path
import hashlib,json,re

ROOT=Path(__file__).resolve().parent
HEAD='''import P196Research13.BOriginalThirteenthSearch
import P196Research13.BThirteenthActualBackwardBoundary
import P196Research13.BThirteenthActualBackwardZero
import P196Research13.BDeltaOneFullWord

/-! The SAME canonical array supplied by the original sharp-B producer
belongs to the restricted terminal census and has an exact m-column backward
zero path. The final input tail is derived from the original t-1 S_m word;
it is not an additional assumption. The chronological twelve-row prefix
and separate thirteenth physical tail are both retained.
No finite closure, maximum path length, or P196 exclusion is asserted.
New source is pending compilation, official replay and imported-type audit. -/
namespace P196Research13.BOriginalThirteenthBackward

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthActualSearch
open P196Research13.BThirteenthLargeWidthSearch
open P196Research13.BThirteenthBackwardBoundary
open P196Research13.BThirteenthBackwardZero
open P196Research13.BThirteenthActualBackwardBoundary
open P196Research13.BThirteenthActualBackwardZero

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- This is the exact twelve-plus-one factorization used by the restricted
terminal DAG: the last incoming edge must have input ([15,5],some0).
The definition asserts no evaluated cardinality. -/
def restrictedTerminal13 : List (List State × Tail) :=
  (incoming ⟨0,2,true⟩ ([11,11],some 0)).flatMap fun e =>
    if e.2 = ([15,5],some 0) then
      (backwardPaths (rowTypes13.take 12) ([15,5],some 0)).map fun v =>
        (v.1 ++ [e.1],v.2)
    else []

private theorem prefix_congr (q r : Nat → Nat) (k : Nat)
    (h : ∀ i, i < k → q i = r i) : wordPrefix q k = wordPrefix r k := by
  have hs : ∀ n start, start + n ≤ k → segment q start n = segment r start n := by
    intro n
    induction n with
    | zero => intro start hstart; rfl
    | succ n ih =>
        intro start hstart
        simp only [segment]
        rw [h start (by omega),ih (start + 1) (by omega)]
  exact hs k 0 (by omega)

private theorem canonical_columns {n L : Nat} {d e : Nat → Nat}
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i, i < L → columnSum d L i = columnSum e L i := by
  have h := (SevenColumnKernel.PalindromeBridge.canonical_unique hd he).2
  intro i hi
  simp only [columnSum,reflected]
  rw [h i hi,h (L - 1 - i) (by omega)]

private theorem canonical_successor {n K L : Nat} {e d : Nat → Nat}
    (he : Canonical n e K) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e K) K = L ∧
      ∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i := by
  obtain ⟨f,hnext,hrep⟩ := representation_next n e (columnSum e K) K he (fun _ _ => rfl)
  obtain ⟨hW,hdigits⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hnext hd
  refine ⟨hW,?_⟩
  rw [hW] at hrep hdigits
  intro i hi
  rw [← hrep i hi]
  simp only [columnSum,reflected]
  rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]

private theorem canonical_array_dynamics (u k : Nat) (q : Nat → Nat → Nat)
    (hrows : ∀ j, j ≤ 13 → ∃ e : Nat → Nat,
      Canonical (orbit 196 (u + j)) e (width13 k j) ∧ q j = columnSum e (width13 k j)) :
    (∀ j, j < 13 → Admissible (width13 k j) (q j)) ∧
    (∀ j, j < 13 → carry (q j) (width13 k j) = overflow13 j) ∧
    (∀ j, j < 13 → ∀ i, i < width13 k (j + 1) →
      nextColumns (q j) (width13 k j) i = q (j + 1) i) := by
  have ha : ∀ j, j < 13 → Admissible (width13 k j) (q j) := by
    intro j hj
    obtain ⟨e,he,hq⟩ := hrows j (by omega)
    rw [hq]
    exact NormalizationBridge.canonical_admissible _ _ _ he
  have hnext : ∀ j, j < 13 →
      nextWidth (q j) (width13 k j) = width13 k (j + 1) ∧
      ∀ i, i < width13 k (j + 1) → nextColumns (q j) (width13 k j) i = q (j + 1) i := by
    intro j hj
    obtain ⟨e,he,hq⟩ := hrows j (by omega)
    obtain ⟨f,hf,hr⟩ := hrows (j + 1) (by omega)
    have hf' : Canonical (step (orbit 196 (u + j))) f (width13 k (j + 1)) := by
      change Canonical (orbit 196 ((u + j) + 1)) f (width13 k (j + 1))
      simpa only [Nat.add_assoc] using hf
    rw [hq,hr]
    exact canonical_successor he hf'
  refine ⟨ha,?_,fun j hj => (hnext j hj).2⟩
  intro j hj
  have hdiff : width13 k (j + 1) = width13 k j + overflow13 j := by
    have hs : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨
        j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [width13,overflow13] <;> omega
  have hw := (hnext j hj).1
  have hb := carry_bounded (q j) (width13 k j) (ha j hj).2.2.1 (width13 k j) (by omega)
  unfold nextWidth at hw
  split at hw <;> omega

/-- These two literal return positions occur in a private helper of the
accepted FullWord module. This local binding only exposes their list values. -/
private theorem source_return_values (m : Nat) :
    (ZeroGapB.source m).getD (m + 2) 0 = 15 ∧
    (ZeroGapB.source m).getD (m + 3) 0 = 5 := by
  constructor
  · change (List.replicate m 9 ++ [15,5]).getD m 0 = 15
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
    simp
  · change (List.replicate m 9 ++ [15,5]).getD (m + 1) 0 = 5
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp)]
    simp only [List.length_replicate]
    rw [show m + 1 - m = 1 by omega]
    rfl

'''

FACTS='''(∀ j, j < 13 → Admissible (width13 (m + 2) j) (q j)) ∧
    (∀ j, j < 13 → carry (q j) (width13 (m + 2) j) = overflow13 j) ∧
    (∀ j, j < 13 → ∀ i, i < width13 (m + 2) (j + 1) →
      nextColumns (q j) (width13 (m + 2) j) i = q (j + 1) i) ∧
    wordPrefix (q 12) (2 * m + 9) = ZeroGapB.source m ++ [0] ++ ZeroGapB.source m ∧
    wordPrefix (q 13) (2 * m + 9) = ZeroGapB.target m 11 ++ [0] ++ ZeroGapB.target m 11 ∧
    ([q 12 (m + 2),q 12 (m + 3)],some (q 12 (m + 4))) = ([15,5],some 0) ∧
    ([q 13 (m + 2),q 13 (m + 3)],some (q 13 (m + 4))) = ([11,11],some 0) ∧
    TypedFlush rowTypes13 (ports13 (m + 2) q (m + 2)) ([],some (q 0 (m + 2)))
      ([11,11],some 0) ∧
    TypedFlush (rowTypes13.take 12) ((ports13 (m + 2) q (m + 2)).take 12)
      ([],some (q 0 (m + 2))) ([15,5],some 0) ∧
    PhysicalTail (state13 (m + 2) q 12 (m + 2)) [15,5] (some 0) [11,11] (some 0) ∧
    ((ports13 (m + 2) q (m + 2)).map norm,([],some (q 0 (m + 2)))) ∈ restrictedTerminal13 ∧
    BoundedZeroPath m (ports13 (m + 2) q 2) (ports13 (m + 2) q (m + 2)) ∧
    (ports13 (m + 2) q 2).map norm ∈ backwardZeros m ((ports13 (m + 2) q (m + 2)).map norm)'''

TYPE1='''(t m : Nat) (d : Nat → Nat) (q : Nat → Nat → Nat)
    (ht : 13 ≤ t) (hm : 1 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) = ZeroGapB.target m 11)
    (hc : carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hrows : ∀ j, j ≤ 13 → ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 13 + j)) e (width13 (m + 2) j) ∧
      q j = columnSum e (width13 (m + 2) j)) :
    '''+FACTS

BODY1=''' := by
  obtain ⟨ha,hclock,hnext⟩ := canonical_array_dynamics (t - 13) (m + 2) q hrows
  have hw12 : width13 (m + 2) 12 = 2 * m + 9 := by simp [width13] <;> omega
  have hw13 : width13 (m + 2) 13 = 2 * m + 9 := by simp [width13] <;> omega
  obtain ⟨f13,hf13,hq13⟩ := hrows 13 (by omega)
  rw [hw13,show t - 13 + 13 = t by omega] at hf13
  rw [hw13] at hq13
  have heq13 : ∀ i, i < 2 * m + 9 → q 13 i = columnSum d (2 * m + 9) i := by
    intro i hi
    rw [hq13]
    exact canonical_columns hf13 hcan i hi
  have hp13 : wordPrefix (q 13) (m + 4) = ZeroGapB.target m 11 :=
    (prefix_congr (q 13) (columnSum d (2 * m + 9)) (m + 4)
      (fun i hi => heq13 i (by omega))).trans hp
  have hzD := centre_zero_of_overflow_palindrome (orbit 196 t) (m + 4) d
    (by simpa only [show 2 * (m + 4) + 1 = 2 * m + 9 by omega] using hcan)
    (by simpa only [show 2 * (m + 4) + 1 = 2 * m + 9 by omega] using hc) hpal
  have hz13 : q 13 (m + 4) = 0 := by
    rw [heq13 (m + 4) (by omega)]
    simpa only [show 2 * (m + 4) + 1 = 2 * m + 9 by omega] using hzD
  have hleft13 : q 13 (m + 2) = 11 := by
    have h := exported_target_letter (q 13) m (m + 2) hp13 (by omega)
    simpa only [if_neg (show ¬ m + 2 < 2 by omega),if_neg (show ¬ m + 2 < m + 2 by omega)] using h
  have hright13 : q 13 (m + 3) = 11 := by
    have h := exported_target_letter (q 13) m (m + 3) hp13 (by omega)
    simpa only [if_neg (show ¬ m + 3 < 2 by omega),if_neg (show ¬ m + 3 < m + 2 by omega)] using h
  obtain ⟨_,e1,_,_,he1,_,_,_,_,_,hp1,_,_,_⟩ :=
    ZeroGapBThirdActual.previous_three_B_prefixes t (2 * m + 9) m 11 d
      (by omega) hm hcan (Or.inr rfl) (by omega) hp
  obtain ⟨f12,hf12,hq12⟩ := hrows 12 (by omega)
  rw [hw12,show t - 13 + 12 = t - 1 by omega] at hf12
  rw [hw12] at hq12
  have heq12 : ∀ i, i < 2 * m + 9 → q 12 i = columnSum e1 (2 * m + 9) i := by
    intro i hi
    rw [hq12]
    exact canonical_columns hf12 he1 i hi
  have hp12 : wordPrefix (q 12) (m + 4) = ZeroGapB.source m :=
    (prefix_congr (q 12) (columnSum e1 (2 * m + 9)) (m + 4)
      (fun i hi => heq12 i (by omega))).trans hp1
  have ha12 : Admissible (2 * m + 9) (q 12) := by
    simpa only [hw12] using ha 12 (by omega)
  have ha13 : Admissible (2 * m + 9) (q 13) := by
    rw [hq13]
    exact NormalizationBridge.canonical_admissible _ _ _ hf13
  have hc12 : carry (q 12) (2 * m + 9) = 0 := by
    simpa only [hw12,overflow13] using hclock 12 (by omega)
  have hn12 : ∀ i, i < 2 * m + 9 → nextColumns (q 12) (2 * m + 9) i = q 13 i := by
    simpa only [hw12,hw13] using hnext 12 (by omega)
  have hlast : nextColumns (q 12) (2 * m + 9) (m + 3) = 11 :=
    (hn12 (m + 3) (by omega)).trans hright13
  have hcentre : nextColumns (q 12) (2 * m + 9) (m + 4) = 0 :=
    (hn12 (m + 4) (by omega)).trans hz13
  have hz12 := BDeltaOneFullWord.source_centre_zero (q 12) m ha12 hc12 hp12 hlast hcentre
  have hfull12 := BDeltaOneFullWord.source_full_word (q 12) m ha12 hc12 hp12 hlast hcentre
  have hfull13 := BDeltaOneFullWord.target_full_word (q 13) m ha13 hp13 hz13
  have hleft12 : q 12 (m + 2) = 15 :=
    (ZeroGapBWhole.prefix_value (q 12) (m + 4) (ZeroGapB.source m)
      hp12 (m + 2) (by omega)).trans (source_return_values m).1
  have hright12 : q 12 (m + 3) = 5 :=
    (ZeroGapBWhole.prefix_value (q 12) (m + 4) (ZeroGapB.source m)
      hp12 (m + 3) (by omega)).trans (source_return_values m).2
  have htail12 : ([q 12 (m + 2),q 12 (m + 3)],some (q 12 (m + 4))) = ([15,5],some 0) := by
    rw [hleft12,hright12,hz12]
  have htail13 : ([q 13 (m + 2),q 13 (m + 3)],some (q 13 (m + 4))) = ([11,11],some 0) := by
    rw [hleft13,hright13,hz13]
  obtain ⟨hfull,hprefix,hlastTail⟩ :=
    actual_typed_thirteen_boundary (m + 2) q (by omega) ha hclock hnext
  have hn3 : m + 2 + 1 = m + 3 := by omega
  have hn4 : m + 2 + 2 = m + 4 := by omega
  rw [hn3,hn4,hleft13,hright13,hz13] at hfull
  rw [hn3,hn4,hleft12,hright12,hz12] at hprefix
  rw [hn3,hn4,hleft12,hright12,hz12,hleft13,hright13,hz13] at hlastTail
  have hport : norm (state13 (m + 2) q 12 (m + 2)) ∈ portStates 0 := by
    simp only [state13,hw12]
    apply bounded_port_mem (actualState (2 * m + 9) (q 12) (m + 2)) 0 hc12
    · exact carry_bounded (q 12) (2 * m + 9) ha12.2.2.1 (m + 2) (by omega)
    · exact carry_bounded (q 12) (2 * m + 9) ha12.2.2.1 (2 * m + 9 - (m + 2)) (by omega)
    · simp [actualState,hc12]
  have hinput : ([15,5],some 0) ∈ tailInputs 2 true := by
    exact odd_tail_mem [15,5] 0 (by intro a ha'; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'; rcases ha' with rfl | rfl <;> omega) (by omega)
  have hlastMem := incoming_physical_complete ⟨0,2,true⟩
    (state13 (m + 2) q 12 (m + 2)) ([15,5],some 0) ([11,11],some 0) hport hinput hlastTail
  have hprefixMem := typed_flush_backward_complete hprefix
  have hrestricted : ((ports13 (m + 2) q (m + 2)).map norm,([],some (q 0 (m + 2)))) ∈ restrictedTerminal13 := by
    unfold restrictedTerminal13
    apply List.mem_flatMap.mpr
    refine ⟨(norm (state13 (m + 2) q 12 (m + 2)),([15,5],some 0)),hlastMem,?_⟩
    simp only [if_pos rfl]
    apply List.mem_map.mpr
    refine ⟨(((ports13 (m + 2) q (m + 2)).take 12).map norm,([],some (q 0 (m + 2)))),hprefixMem,?_⟩
    rfl
  have hzero := actual_thirteen_zero_path m q ha hnext hp13
  exact ⟨ha,hclock,hnext,hfull12,hfull13,htail12,htail13,hfull,hprefix,hlastTail,
    hrestricted,hzero,inverse_zero_path_complete hzero⟩

'''

TYPE2='''(t m : Nat) (d : Nat → Nat) (ht : 110 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) = ZeroGapB.target m 11)
    (hc : carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    125 ≤ t ∧ 23 ≤ m ∧ ∃ e13 : Nat → Nat,
      Canonical (orbit 196 (t - 13)) e13 (2 * m + 5) ∧
      ((carry (columnSum e13 (2 * m + 5)) (2 * m + 5) = 1 ∧
        wordPrefix (columnSum e13 (2 * m + 5)) 3 ∈
          BDeltaOneThirteenthNongrowthProfiles.growthSources) ∨
       (carry (columnSum e13 (2 * m + 5)) (2 * m + 5) = 0 ∧
        ∃ q : Nat → Nat → Nat,
          q 0 = columnSum e13 (2 * m + 5) ∧
          (∀ j, j ≤ 13 → ∃ e : Nat → Nat,
            Canonical (orbit 196 (t - 13 + j)) e (width13 (m + 2) j) ∧
            q j = columnSum e (width13 (m + 2) j)) ∧
          Reach22 (searchAt m q (m + 2)) ∧ qualifies22 (searchAt m q (m + 2)) = true ∧
          ('''+FACTS+''')))'''

BODY2=''' := by
  obtain ⟨ht125,hm23,e13,he13,hcases⟩ :=
    BOriginalThirteenthSearch.actual_original_sharp_thirteenth_search_split
      t m d ht hcan hp hc hpal
  refine ⟨ht125,hm23,e13,he13,?_⟩
  rcases hcases with hgrowth | ⟨hc13,q,hq0,hrows,hreach,hqual⟩
  · exact Or.inl hgrowth
  · exact Or.inr ⟨hc13,q,hq0,hrows,hreach,hqual,
      canonical_array_restricted_backward t m d q (by omega) (by omega)
        hcan hp hc hpal hrows⟩

#print axioms canonical_array_restricted_backward
#print axioms actual_original_sharp_restricted_backward_split
end P196Research13.BOriginalThirteenthBackward
'''

SOURCE=HEAD+'''/-- A supplied array of the SAME original canonical rows yields every
clock/join and the restricted terminal boundary, with no extra source-tail
or forward-completion premise. -/
theorem canonical_array_restricted_backward
    '''+TYPE1+BODY1+'''/-- The unchanged original sharp-B interface retains its complementary
branch. Its ordinary branch now lies in the restricted terminal inverse
problem at exactly m backward zero columns. -/
theorem actual_original_sharp_restricted_backward_split
    '''+TYPE2+BODY2
source_path=ROOT/'BOriginalThirteenthBackward.lean.txt'
assert not source_path.exists()
source_path.write_text(SOURCE)

opens=HEAD[HEAD.index('open Lychrel196'):HEAD.index('/-- This is')]
AUDIT='''import P196Research13.BOriginalThirteenthBackward
open P196Research13
open P196Research13.BOriginalThirteenthBackward
'''+opens
for name,typ,args in [
 ('canonical_array_restricted_backward',TYPE1,'t m d q _ht _hm _hcan _hp _hc _hpal _hrows'),
 ('actual_original_sharp_restricted_backward_split',TYPE2,'t m d _ht _hcan _hp _hc _hpal')]:
 audit_type=re.sub(r'\b(h(?:t|m|can|p|c|pal|rows))\b',r'_\1',typ)
 AUDIT+='example '+audit_type+' :=\n  '+name+' '+args+'\n\n'
 AUDIT+='#print axioms '+name+'\n\n'
audit_path=ROOT/'BOriginalThirteenthBackward.ImportedAudit.lean.txt'
assert not audit_path.exists()
audit_path.write_text(AUDIT)
files=[]
for p in [source_path,audit_path,Path(__file__)]:
 b=p.read_bytes();files.append({'path':p.name,'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)})
manifest={'status':'SOURCE_ONLY_PENDING_NATIVE','modules':1,'public_theorems':2,'native_processes':0,
 'physical_queries':0,'ordinary_orbit_evaluations':0,'files':files,
 'restricted_terminal_interface':'Exact final input ([15,5],some0), twelve-plus-one factorization; no asserted evaluated cardinality or closure.'}
(ROOT/'source_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(manifest))
