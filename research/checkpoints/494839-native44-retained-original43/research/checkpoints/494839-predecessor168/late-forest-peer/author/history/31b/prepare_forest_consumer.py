from pathlib import Path
import hashlib,json
R=Path('/workspace/scratch/494839441414')
P=R/'semantic_third79_certificate_preparation'
O=P/'forest_consumer'
(O/'source/P196/W20ScalarT240').mkdir(parents=True,exist_ok=True)
old=(P/'source/P196/W20ScalarT240/Terminal53Stronger79CertificateConsumer.lean.txt').read_text()
start=old.index('theorem caps_late_negative_certificate_excluded')
end=old.index('\n#print axioms',start)
block=old[start:end]
operations=[
 ('caps_late_negative_certificate_excluded','caps_late_negative_forest_excluded'),
 ('PrefixTree','Forest'),
 ('trees','forests'),
 ('treeStepClaim','forestStepClaim'),
 ('members','forestMembers'),
 ('ActualPrefixLateForward.caps_tree_forward_mem78','caps_forest_forward_mem78')]
records=[]
for before,after in operations:
    n=block.count(before)
    if n:records.append({'before':before,'after':after,'occurrences':n});block=block.replace(before,after)
inverse=block
for operation in reversed(records):inverse=inverse.replace(operation['after'],operation['before'])
assert inverse==old[start:end]
prefix='''import P196.W20ScalarT240.Terminal53Stronger79CertificateConsumer
import P196.W20ScalarT240.PrefixTreeForest

namespace W20ScalarT240.Terminal53Stronger79
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Reuse a finite certificate under a stronger actual target guard. -/
theorem forest_step_strengthen_guard
    (s : Nat) (srcs : List (List Nat)) (dst : Forest)
    (weak strong : List Nat → Bool)
    (hguard : ∀ q, strong q=true → weak q=true)
    (h : forestStepClaim s srcs dst weak) :
    forestStepClaim s srcs dst strong := by
  intro c
  apply List.all_eq_true.mpr
  intro q hq
  simp only [decide_eq_true_eq]
  intro he hg
  have certificate := of_decide_eq_true (List.all_eq_true.mp (h c) q hq)
  exact certificate he (hguard _ hg)

/-- Late analogue of the existing forest transport. It uses the SAME actual
omitted-suffix carry and unwrapped physical successor as LateForward. -/
theorem caps_forest_forward_mem78
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs0 : 53≤s) (hs : s≤78)
    (k : Nat) (hk0 : 0<k) (hkw : k≤width)
    (srcs : List (List Nat)) (dst : Forest) (guard : List Nat → Bool)
    (hsrc : (rows.getD (b+s) []).take k∈srcs)
    (hguard : guard ((rows.getD (b+(s+1)) []).take (k-advance s))=true)
    (hstep : forestStepClaim s srcs dst guard) :
    (rows.getD (b+(s+1)) []).take (k-advance s)∈forestMembers dst := by
  let src := (rows.getD (b+s) []).take k
  let target := (rows.getD (b+(s+1)) []).take (k-advance s)
  let inward := (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2
  have he : partialEdgeB s src target inward=true :=
    ActualPrefixLateForward.caps_window_partial_edge78 width rows hc b hb s hs k hk0 hkw
  have hf := partial_edge_forward s src target inward he
  let c : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩
  have certificate := of_decide_eq_true (List.all_eq_true.mp (hstep c) src hsrc)
  change partialEdgeB s src ((partialRaw s src inward).drop (advance s)) inward=true →
    guard ((partialRaw s src inward).drop (advance s))=true →
    forestContains ((partialRaw s src inward).drop (advance s)) dst=true at certificate
  rw [←hf.2] at certificate
  exact forest_contains_mem target dst (certificate he hguard)

/-- This conditional consumer preserves old finite trees as forest leaves.
Only the new layer needs new finite transition obligations. The complete
phase65 predicate and actual guards are reused from the prior consumer. -/
'''
source=prefix+block+'''

#print axioms forest_step_strengthen_guard
#print axioms caps_forest_forward_mem78
#print axioms caps_late_negative_forest_excluded
end W20ScalarT240.Terminal53Stronger79
'''
def pin(s):
    b=s.encode();return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
path=O/'source/P196/W20ScalarT240/Terminal53Stronger79ForestConsumer.lean.txt';path.write_text(source)
receipt={'schema':'p196-stronger79-late-forest-consumer-source-v1','source':pin(source),
         'module':'P196.W20ScalarT240.Terminal53Stronger79ForestConsumer','namespace':'W20ScalarT240.Terminal53Stronger79',
         'old_consumer':pin(old),'conditional_proof_exact_inverse':records,
         'conditional_whole_inverse_verified':True,'reason':'Existing forest actual transport ends at52. The new53..78 bridge is needed only to reuse old finite trees without rechecking their transitions.',
         'old_finite_results_reproved':0,'query_calls':0,'Lean_invocations':0,'status':'NOT_INVOKED'}
(O/'SOURCE_ASSEMBLY.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n')
print(json.dumps(receipt,ensure_ascii=False))
