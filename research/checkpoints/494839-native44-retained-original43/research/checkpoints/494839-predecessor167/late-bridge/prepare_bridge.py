from pathlib import Path
import json,hashlib
W=Path('/workspace/scratch/494839441414')
O=W/'semantic_third79_certificate_preparation'
O.mkdir(parents=True,exist_ok=True)
module='P196.W20ScalarT240.Terminal53Stronger79CertificateConsumer'
head='''import P196.W20ScalarT240.Terminal65FourPrefixThrough79Actual

namespace W20ScalarT240.Terminal53Stronger79
open ExceptionalPrefix PrefixTreeMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Before65 this is the unconditional physical head guard. At65 the
complete independently generated45-prefix predicate is additionally used. -/
def terminalGuard (s : Nat) (q : List Nat) : Bool :=
  Terminal65FourPrefixThrough79.headGuard s q &&
    (if s=65 then decide (q ∈ Terminal65FourPrefixThrough79.live65) else true)

/-- The endpoint predicate is already an actual-cap theorem. No chosen
terminal, free incoming carry, or new finite classification is assumed. -/
theorem caps_terminal_guard
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (s : Nat) (hs : s≤65) (k : Nat) (hk : 0<k)
    (hk65 : s=65 → k=4) :
    terminalGuard s ((rows.getD (b+s) []).take k)=true := by
  unfold terminalGuard
  apply Bool.and_eq_true.mpr
  constructor
  · exact Terminal65FourPrefixThrough79.caps_actual_head_guard79
      width rows hc b hb s (by omega) k hk
  · by_cases h65 : s=65
    · subst s
      have hfour : k=4 := hk65 rfl
      subst k
      simpa only [if_pos rfl,decide_eq_true_eq] using
        Terminal65FourPrefixThrough79.caps_phase65_retained_four_prefix
          width rows hc b hb (by omega)
    · simp only [if_neg h65]

/-- Conditional consumer for a future saved-result finite certificate.
All twelve complete treeStepClaim obligations and the empty terminal tree
remain explicit parameters. The same actual seven-prefix is transported to
its same actual four-prefix at65, retaining the actual carry on every edge.
The original incoming/preimage/c22,c23,c24 context is discharged upstream
when establishing membership at53 and is not replaced by a new witness. -/
theorem caps_late_negative_certificate_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (trees : Nat → PrefixTree)
    (hsteps : ∀ s : Nat, 53≤s → s≤64 →
      treeStepClaim s (members (trees s)) (trees (s+1)) (terminalGuard (s+1)))
    (hempty65 : members (trees 65)=[]) :
    (rows.getD (b+53) []).take 7 ∉ members (trees 53) := by
  intro initial
  let Q (s : Nat) := rows.getD (b+s) []
  have at53_actual : (Q 53).take 7 ∈ members (trees 53) := initial
'''
depth={s:7-((s-1)//4-13) for s in range(53,66)}
assert depth[53]==7 and depth[65]==4
blocks=[]
for s in range(53,65):
 k=depth[s];j=depth[s+1]
 blocks.append(f'''  have at{s+1}_actual : (Q {s+1}).take {j} ∈ members (trees {s+1}) := by
    exact ActualPrefixLateForward.caps_tree_forward_mem78 width rows hc b hb
      {s} (by decide) (by decide) {k} (by decide) (by omega)
      (members (trees {s})) (trees {s+1}) (terminalGuard {s+1}) at{s}_actual
      (caps_terminal_guard width rows hc b hb hw15 {s+1} (by decide) {j}
        (by decide) (by intro h; omega))
      (hsteps {s} (by decide) (by decide))
''')
tail='''  simpa only [hempty65,List.not_mem_nil] using at65_actual

#print axioms caps_terminal_guard
#print axioms caps_late_negative_certificate_excluded
end W20ScalarT240.Terminal53Stronger79
'''
t=head+''.join(blocks)+tail
p=O/('source/'+module.replace('.','/')+'.lean.txt');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(t)
def pin(p):
 b=p.read_bytes();return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
record={'schema':'p196-third79-conditional-bridge-source-v1','source':pin(p),'module':module,'namespace':'W20ScalarT240.Terminal53Stronger79','imports':['P196.W20ScalarT240.Terminal65FourPrefixThrough79Actual'],'status':'NOT_INVOKED','depth_schedule':depth,'existing_endpoint':'W20ScalarT240.Terminal65FourPrefixThrough79.caps_phase65_retained_four_prefix','existing_endpoint_source':'f2cd8ac3f316754d6d27d288944e0017496b431a','actual_transports':12,'new_finite_proofs':0,'required_finite_obligations':['Twelve full treeStepClaim certificates53..64 with terminalGuard','members(trees65)=[]','Upstream actual phase53 seven-prefix membership preserving the same original preimage and c22/c23/c24 context'],'qualification':'This generic conditional source does not claim any stronger79 root exclusion, no original15 width15 derivation, and no completed future result. The existing global endpoint is reused directly.','query_invocations':0,'Lean_invocations':0}
(O/'BRIDGE_SOURCE.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
