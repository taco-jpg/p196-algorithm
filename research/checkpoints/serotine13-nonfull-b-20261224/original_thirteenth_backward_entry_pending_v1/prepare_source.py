from pathlib import Path
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent/'p196_original_thirteenth_backward/prepare_source.py'
assert hashlib.sha256(BASE.read_bytes()).hexdigest()=='b758ae63787461d1cd53e44efa2e2dda67872ab3a6b35272aa50edbedae1e724'
values={}
def literal(node):
 if isinstance(node,ast.Constant) and isinstance(node.value,str):return node.value
 if isinstance(node,ast.Name):return values[node.id]
 if isinstance(node,ast.BinOp) and isinstance(node.op,ast.Add):return literal(node.left)+literal(node.right)
 raise ValueError('Nonliteral type template')
for node in ast.parse(BASE.read_text()).body:
 if isinstance(node,ast.Assign) and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
  if node.targets[0].id in ['FACTS','TYPE2']:values[node.targets[0].id]=literal(node.value)
assert values['TYPE2'].endswith(values['FACTS']+')))')
TYPE=values['TYPE2'][:-3]+''') ∧
          (∃ a ∈ ([2,3,7,8] : List Nat), wordPrefix (q 0) 3 = [5,14,a]) ∧
          normalize (node13 m q 2) ∈ layers13 2))'''

HEAD='''import P196Research13.BOriginalThirteenthBackward
import P196Research13.BThirteenthZeroEntry

/-! Original sharp-B history simultaneously reaches the finite cut2 inlet,
the restricted terminal boundary and the exact m-column zero path.
The source prefix is derived from accepted original thirteenth history on
the SAME canonical array; no arbitrary inlet premise is added.
No finite graph closure, entry-list evaluation or P196 exclusion is asserted.
Source remains pending compilation, official replay and full imported audit. -/
namespace P196Research13.BOriginalThirteenthBackwardEntry
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Agent107.FoldedTransducer
open Direct196Overflow Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthActualSearch
open P196Research13.BThirteenthLargeWidthSearch
open P196Research13.BThirteenthPrefix
open P196Research13.BThirteenthBackwardBoundary
open P196Research13.BThirteenthBackwardZero
open P196Research13.BOriginalThirteenthBackward
open P196Research13.BThirteenthZeroEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem canonical_prefix {n L k : Nat} {d e : Nat → Nat}
    (hd : Canonical n d L) (he : Canonical n e L) (hk : k ≤ L) :
    wordPrefix (columnSum d L) k = wordPrefix (columnSum e L) k := by
  have hdigits := (SevenColumnKernel.PalindromeBridge.canonical_unique hd he).2
  have hcols : ∀ i, i < L → columnSum d L i = columnSum e L i := by
    intro i hi
    simp only [columnSum,reflected]
    rw [hdigits i hi,hdigits (L - 1 - i) (by omega)]
  have h := Agent124.PrefixK.projectK_congr k (columnSum d L) (columnSum e L) L hcols
  simpa only [Agent124.PrefixK.projectK_long k (columnSum d L) L hk,
    Agent124.PrefixK.projectK_long k (columnSum e L) L hk] using h

/-- The other thirteenth alternative has a different SAME row1 width.
Canonical uniqueness rules it out before any prefix transport is made. -/
private theorem source_prefix_of_array
    (t m : Nat) (d : Nat → Nat) (q : Nat → Nat → Nat)
    (ht : 113 ≤ t) (hm : 4 ≤ m)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) = ZeroGapB.target m 11)
    (hc : carry (columnSum d (2 * m + 9)) (2 * m + 9) = 1)
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hrows : ∀ j, j ≤ 13 → ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 13 + j)) e (width13 (m + 2) j) ∧
      q j = columnSum e (width13 (m + 2) j)) :
    ∃ a ∈ ([2,3,7,8] : List Nat), wordPrefix (q 0) 3 = [5,14,a] := by
  have hw0 : width13 (m + 2) 0 = 2 * m + 5 := by simp [width13] <;> omega
  have hw1 : width13 (m + 2) 1 = 2 * m + 5 := by simp [width13] <;> omega
  obtain ⟨f0,hf0,hq0⟩ := hrows 0 (by omega)
  rw [hw0,Nat.add_zero] at hf0
  rw [hw0] at hq0
  obtain ⟨f1,hf1,_⟩ := hrows 1 (by omega)
  rw [hw1,show t - 13 + 1 = t - 12 by omega] at hf1
  obtain ⟨_,g12,g13,K,_,_,_,hg12,hg13,hcases,_,_⟩ :=
    BDeltaOneThirteenthHistory.actual_delta_one_thirteenth_history
      t m d ht hm hcan hp hc hpal
  have hK : K = 2 * m + 5 :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique hg12 hf1).1
  have hsource : wordPrefix (columnSum g13 (2 * m + 5)) 3 ∈
      BDeltaOneThirteenthProfiles.nongrowthSources := by
    rcases hcases with ⟨hKg,_,_,_⟩ | ⟨_,_,_,hpg⟩
    · omega
    · exact hpg
  have hp0 : wordPrefix (q 0) 3 ∈ BDeltaOneThirteenthProfiles.nongrowthSources := by
    rw [hq0,canonical_prefix hf0 hg13 (by omega : 3 ≤ 2 * m + 5)]
    exact hsource
  simp only [BDeltaOneThirteenthProfiles.nongrowthSources,List.mem_cons,
    List.not_mem_nil,or_false] at hp0
  rcases hp0 with h | h | h | h
  · exact ⟨2,by decide,h⟩
  · exact ⟨3,by decide,h⟩
  · exact ⟨7,by decide,h⟩
  · exact ⟨8,by decide,h⟩

private theorem target_prefix_of_array
    (t m : Nat) (d : Nat → Nat) (q : Nat → Nat → Nat) (ht : 13 ≤ t)
    (hcan : Canonical (orbit 196 t) d (2 * m + 9))
    (hp : wordPrefix (columnSum d (2 * m + 9)) (m + 4) = ZeroGapB.target m 11)
    (hrows : ∀ j, j ≤ 13 → ∃ e : Nat → Nat,
      Canonical (orbit 196 (t - 13 + j)) e (width13 (m + 2) j) ∧
      q j = columnSum e (width13 (m + 2) j)) :
    wordPrefix (q 13) (m + 4) = ZeroGapB.target m 11 := by
  have hw13 : width13 (m + 2) 13 = 2 * m + 9 := by simp [width13] <;> omega
  obtain ⟨f,hf,hq⟩ := hrows 13 (by omega)
  rw [hw13,show t - 13 + 13 = t by omega] at hf
  rw [hw13] at hq
  rw [hq]
  exact (canonical_prefix hf hcan (by omega : m + 4 ≤ 2 * m + 9)).trans hp

'''

BODY=''' := by
  obtain ⟨ht125,hm23,e13,he13,hcases⟩ :=
    actual_original_sharp_restricted_backward_split t m d ht hcan hp hc hpal
  refine ⟨ht125,hm23,e13,he13,?_⟩
  rcases hcases with hgrowth | ⟨hc13,q,hq0,hrows,hreach,hqual,hbackward⟩
  · exact Or.inl hgrowth
  · have hsource := source_prefix_of_array t m d q (by omega) (by omega)
      hcan hp hc hpal hrows
    have htarget := target_prefix_of_array t m d q (by omega) hcan hp hrows
    have hentry := actual_two_column_entry m q (by omega) hbackward.1
      hbackward.2.1 hbackward.2.2.1 hsource htarget
    exact Or.inr ⟨hc13,q,hq0,hrows,hreach,hqual,hbackward,hsource,hentry⟩

#print axioms actual_original_sharp_backward_entry_split
end P196Research13.BOriginalThirteenthBackwardEntry
'''

source=HEAD+'''/-- Unchanged original sharp hypotheses imply either the complementary
growing source or a SAME-row path with both its inlet and restricted terminal
membership certified. Every original clock and full join is retained. -/
theorem actual_original_sharp_backward_entry_split
    '''+TYPE+BODY
s=ROOT/'BOriginalThirteenthBackwardEntry.lean.txt';assert not s.exists();s.write_text(source)
opens=HEAD[HEAD.index('open Lychrel196'):HEAD.index('private theorem canonical_prefix')]
audit_type=re.sub(r'\b(h(?:t|can|p|c|pal))\b',r'_\1',TYPE)
audit='''import P196Research13.BOriginalThirteenthBackwardEntry
open P196Research13
open P196Research13.BOriginalThirteenthBackwardEntry
'''+opens+'example '+audit_type+''' :=
  actual_original_sharp_backward_entry_split t m d _ht _hcan _hp _hc _hpal

#print axioms actual_original_sharp_backward_entry_split
'''
a=ROOT/'BOriginalThirteenthBackwardEntry.ImportedAudit.lean.txt';assert not a.exists();a.write_text(audit)
files=[]
for f in [s,a,Path(__file__)]:
 b=f.read_bytes();files.append({'path':f.name,'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)})
manifest={'status':'SOURCE_ONLY_NATIVE_PENDING','new_modules':1,'new_endpoints':1,
 'separate_scope_addition_to_immutable_e06a8_23':True,'previous8_scope_unchanged':True,
 'combined_new_lane_if_later_selected':{'modules':9,'endpoints':24,'project_closure':195},
 'files':files,'native_processes':0,'physical_queries':0,'ordinary_orbit_evaluations':0,
 'dependency_type_template_sha256':'b758ae63787461d1cd53e44efa2e2dda67872ab3a6b35272aa50edbedae1e724'}
(ROOT/'source_manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps(manifest))
