"""Strengthen the reviewed same-row centre assembly with explicit finite domains."""
from pathlib import Path
import hashlib,json
root=Path('/workspace/scratch/4b38b451f007')
out=root/'p196_thirteenth_actual_backward_boundary'
src=(root/'p196_thirteenth_actual_search_adapter/BThirteenthActualSearch.lean.txt').read_text()
assert hashlib.sha256(src.encode()).hexdigest()=='c350fa8b24964dd8a761f2559b666afb8e1e305e83f88e3db066d35491b7ff30'
body=src.split('theorem actual_thirteen_center_flush',1)[1].split(' := by\n',1)[1].split('  exact ⟨[],(some (q 1 k)),h0,',1)[0]
empty=src.split('private theorem even_nongrowth_tail',1)[1].split('/-- Exact centre transmission',1)[0]
empty='private theorem even_nongrowth_tail'+empty
header='''import P196Research13.BThirteenthBackwardBoundarySpec
import P196Research13.BThirteenthActualSearch

/-! SAME-row finite-domain strengthening of the original thirteen-row centre
adapter. The explicit twelve-row prefix fixes the penultimate tail, so a
conditional backward census may use its actual [15,5]/0 value without losing
history correlation. No new physical query, graph closure or196 membership is
asserted. New source remains pending native verification. -/
namespace P196Research13.BThirteenthActualBackwardBoundary
open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthActualSearch
open P196Research13.BThirteenthBackwardBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem width13_lower (k j : Nat) : 2 * k + 1 ≤ width13 k j := by
  unfold width13
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem actual_port_domain (L : Nat) (q : Nat → Nat) (i : Nat)
    (ha : Admissible L q) (hi : i ≤ L) :
    norm (actualState L q i) ∈ portStates (carry q L) := by
  apply bounded_port_mem (actualState L q i) (carry q L) rfl
  · exact carry_bounded q L ha.2.2.1 i hi
  · exact carry_bounded q L ha.2.2.1 (L - i) (by omega)
  · by_cases hz : carry q L = 0
    · simp [actualState,hz]
    · have he : extended q L (L - i) ≤ 9 := by
        unfold extended
        split
        · exact output_bounded q (L - i)
        · have := carry_bounded q L ha.2.2.1 L (by omega)
          omega
      simp only [actualState,if_neg hz]
      omega

private theorem odd_actual_tail_domain (a : Nat) (q : Nat → Nat) (xs : List Nat)
    (ha : Admissible (2 * a + 1) q) (hx : ∀ b, b ∈ xs → b ≤ 18) :
    (xs,some (q a)) ∈ tailInputs xs.length true := by
  have hb : q a ≤ 18 := ha.2.2.1 a (by omega)
  have he : q a % 2 = 0 := ha.2.2.2.2 a (by omega) (by omega)
  have hdouble : q a = 2 * (q a / 2) := by omega
  rw [hdouble]
  exact odd_tail_mem xs (q a / 2) hx (by omega)

'''
premises='''(k : Nat) (q : Nat → Nat → Nat) (hk : 1 ≤ k)
    (ha : ∀ j, j < 13 → Admissible (width13 k j) (q j))
    (hc : ∀ j, j < 13 → carry (q j) (width13 k j) = overflow13 j)
    (hn : ∀ j, j < 13 → ∀ i, i < width13 k (j + 1) →
      nextColumns (q j) (width13 k j) i = q (j + 1) i)'''
conclusion='''TypedFlush rowTypes13 (ports13 k q k) ([],some (q 0 k))
      ([q 13 k,q 13 (k + 1)],some (q 13 (k + 2))) ∧
    TypedFlush (rowTypes13.take 12) ((ports13 k q k).take 12)
      ([],some (q 0 k)) ([q 12 k,q 12 (k + 1)],some (q 12 (k + 2))) ∧
    PhysicalTail (state13 k q 12 k) [q 12 k,q 12 (k + 1)] (some (q 12 (k + 2)))
      [q 13 k,q 13 (k + 1)] (some (q 13 (k + 2)))'''
text=header+empty+'theorem actual_typed_thirteen_boundary '+premises+' :\n    '+conclusion+' := by\n'+body
text+='''  have hp (j : Nat) (hj : j < 13) :
      norm (state13 k q j k) ∈ portStates (overflow13 j) := by
    have h := actual_port_domain (width13 k j) (q j) k (ha j hj)
      (by have := width13_lower k j; omega)
    simpa only [state13,hc j hj] using h
  have hnone : ∀ a, a ∈ ([] : List Nat) → a ≤ 18 := by simp
  have hone (j : Nat) (hj : j < 13) : ∀ a, a ∈ [q j k] → a ≤ 18 := by
    intro a he
    have heq : a = q j k := List.mem_singleton.mp he
    rw [heq]
    exact (ha j hj).2.2.1 k (by have := width13_lower k j; omega)
  have htwo (j : Nat) (hj : j < 13) :
      ∀ a, a ∈ [q j k,q j (k + 1)] → a ≤ 18 := by
    intro a he
    simp only [List.mem_cons,List.mem_singleton] at he
    rcases he with rfl | rfl
    · exact (ha j hj).2.2.1 k (by have := width13_lower k j; omega)
    · exact (ha j hj).2.2.1 (k + 1) (by have := width13_lower k j; omega)
'''
clock=[0,1,0,0,1,0,0,0,1,1,0,0,0]
pairs=[0,0,1,1,1,1,1,1,1,2,2,2,2]
odd=[True,True,False,False,False,True,True,True,True,False,True,True,True]
for j in range(13):
 xs='[]' if pairs[j]==0 else f'[q {j} k]' if pairs[j]==1 else f'[q {j} k,q {j} (k + 1)]'
 centre=f'q {j} k' if pairs[j]==0 else f'q {j} (k + {pairs[j]})'
 c=f'some ({centre})' if odd[j] else 'none'
 a='k' if pairs[j]==0 else f'(k + {pairs[j]})'
 hbound='hnone' if pairs[j]==0 else f'hone {j} (by decide)' if pairs[j]==1 else f'htwo {j} (by decide)'
 text+=f'  have hp{j} : norm (state13 k q {j} k) ∈ portStates {clock[j]} := by\n    simpa [overflow13] using hp {j} (by decide)\n'
 text+=f'  have hi{j} : ({xs},{c}) ∈ tailInputs {pairs[j]} {str(odd[j]).lower()} := by\n'
 if odd[j]:
  text+=f'    exact odd_actual_tail_domain {a} (q {j}) {xs}\n      (by rw [← hw{j}]; exact ha {j} (by decide)) ({hbound})\n'
 else:text+=f'    exact even_tail_mem {xs} ({hbound})\n'
text+='  refine ⟨?_,?_,h12⟩\n'
for count,final in [(13,'([q 13 k,q 13 (k + 1)],some (q 13 (k + 2)))'),(12,'([q 12 k,q 12 (k + 1)],some (q 12 (k + 2)))')]:
 tys=','.join(f'⟨{clock[j]},{pairs[j]},{str(odd[j]).lower()}⟩' for j in range(count))
 states=','.join(f'state13 k q {j} k' for j in range(count))
 text+=f'  · change TypedFlush [{tys}]\n      [{states}] ([],some (q 0 k)) {final}\n'
 term='TypedFlush.nil _'
 for j in reversed(range(count)):term=f'TypedFlush.cons hp{j} hi{j} h{j} ({term})'
 text+='    exact '+term+'\n'
text+='''
/-- The actual normalized boundary ports occur in the exact complete backward
path list. The final two pairs and centre are the supplied SAME final row. -/
theorem actual_backward_boundary_membership '''+premises+'''
    (hleft : q 13 k = 11) (hright : q 13 (k + 1) = 11)
    (hcentre : q 13 (k + 2) = 0) :
    ((ports13 k q k).map norm,([],some (q 0 k))) ∈
      backwardPaths rowTypes13 ([11,11],some 0) := by
  have h := typed_flush_backward_complete (actual_typed_thirteen_boundary k q hk ha hc hn).1
  simpa only [hleft,hright,hcentre] using h

#print axioms actual_typed_thirteen_boundary
#print axioms actual_backward_boundary_membership
end P196Research13.BThirteenthActualBackwardBoundary
'''
p=out/'BThirteenthActualBackwardBoundary.lean.txt';assert not p.exists();p.write_text(text)
audit='''import P196Research13.BThirteenthActualBackwardBoundary
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.DeltaOneTripleOverflow
open P196Research13.BThirteenthActualSearch
open P196Research13.BThirteenthBackwardBoundary
open P196Research13.BThirteenthActualBackwardBoundary
set_option autoImplicit false

'''
common='''∀ (k : Nat) (q : Nat → Nat → Nat), 1 ≤ k →
    (∀ j, j < 13 → Admissible (width13 k j) (q j)) →
    (∀ j, j < 13 → carry (q j) (width13 k j) = overflow13 j) →
    (∀ j, j < 13 → ∀ i, i < width13 k (j + 1) →
      nextColumns (q j) (width13 k j) i = q (j + 1) i) →
    '''
audit+='example : '+common+conclusion+' := actual_typed_thirteen_boundary\n\n'
audit+='example : '+common+'''q 13 k = 11 → q 13 (k + 1) = 11 → q 13 (k + 2) = 0 →
    ((ports13 k q k).map norm,([],some (q 0 k))) ∈
      backwardPaths rowTypes13 ([11,11],some 0) := actual_backward_boundary_membership

#print axioms actual_typed_thirteen_boundary
#print axioms actual_backward_boundary_membership
'''
(out/'BThirteenthActualBackwardBoundary.ImportedAudit.lean.txt').write_text(audit)
rows=[]
for p in sorted(out.glob('*')):
 if p.is_file():
  b=p.read_bytes();rows.append({'path':p.name,'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()})
receipt={'status':'COMPLETE_SOURCE_NATIVE_PENDING','source_assembly_reused':'c350fa8b24964dd8a761f2559b666afb8e1e305e83f88e3db066d35491b7ff30','purpose':'Strengthen explicit same-row intermediate tails with finite input and port domains, retaining the twelve-row prefix and final original tail','public_endpoints':2,'native_processes':0,'physical_queries':0,'files':rows}
(out/'source_manifest.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
