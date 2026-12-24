"""Assemble residual5 checks while reusing checked suffix chains."""
from pathlib import Path
import json,hashlib,re
W=Path('/workspace/scratch/d64b00a14a2d');R=Path('/workspace/scratch/p196_d64b_recovery_20261223')
D=R/'remote_progress/prefix174135_residual_once';O=R/'remote_progress/prefix174135_proof'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(D/'result.json')=='16bc78ed01198f888234b54a25cd8f51dd70a7b774c19e65f62ff75dd49ab72a'
result=json.loads((D/'result.json').read_text())
assert result['status']=='EMPTY_RESIDUAL_AFTER_SAVED_FAMILY_JOINS'
assert result['new_transition_evaluations']==42 and result['completed_edges']==5
old=W/'carry_invariant/prefix1741314_remaining/source/P196/N228RootPrefix1741314/Opening.lean'
assert sha(old)=='218680f8fe47b71a8f61f353aa35da01cceca27a96fddd0a610ff765383a269d'
low_block=old.read_text().split('theorem low_impossible',1)[1].split('theorem middle_impossible',1)[0]
chain=low_block[low_block.index('  have h6 :='):].rstrip()
parts=['''import P196.N228RootPrefix1741314.Opening
import P196.N228ClosingPrefix174.FiveResidual

namespace N228RootPrefix174135
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
''']
for phase in range(5):
 rows=result['phase_records'][phase]['remaining']
 if phase==0:rows=[x for x in rows if x[-1]<2]
 parts.append('def prefixes'+str(phase)+' : List (List Nat) := '+json.dumps(rows,separators=(',',':'))+'\n')
parts.append('def two0 : List (List Nat) := [[17,4,13,5,2]]\n')
for phase in range(5):
 target='prefixes'+str(phase+1) if phase<4 else 'N228RootPrefix174133.prefixes5'
 parts.append(f'''
theorem checked{phase} : stepCheck (tableFrame {phase}) prefixes{phase} {target} = true := by
  decide +kernel

theorem step{phase} (Q Z : List Nat) (hE : Accept (tableFrame {phase}) Q Z)
    (hp : HasPrefix prefixes{phase} Q) : HasPrefix {target} Z :=
  transfer (tableFrame {phase}) prefixes{phase} {target} Q Z
    (by decide) (by decide) (by decide) checked{phase} hp hE
''')
parts.append('''
theorem two_checked0 : stepCheck (tableFrame 0) two0
    N228RootPrefix1741314.low1 = true := by
  decide +kernel

theorem two_step0 (Q Z : List Nat) (hE : Accept (tableFrame 0) Q Z)
    (hp : HasPrefix two0 Q) : HasPrefix N228RootPrefix1741314.low1 Z :=
  transfer (tableFrame 0) two0 N228RootPrefix1741314.low1 Q Z
    (by decide) (by decide) (by decide) two_checked0 hp hE

/-- The suffix chain acts on the same actual intermediate word and suffix. -/
theorem no_literal_from_phase5 (Q : Nat → List Nat)
    (h5 : HasPrefix N228RootPrefix174133.prefixes5 (Q 5))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
'''+chain+'\n')
parts.append('''
theorem no_literal_low (Q : Nat → List Nat)
    (h0 : HasPrefix prefixes0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  exact no_literal_from_phase5 Q h5 hE

theorem no_literal_two (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0=[17,4,13,5,2]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix two0 (Q 0) := ⟨[17,4,13,5,2],by decide,T,hroot⟩
  have h1 := two_step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := N228RootPrefix1741314.low1_transfer (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := N228RootPrefix1741314.low2_transfer (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := N228RootPrefix1741314.low3_transfer (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := N228RootPrefix1741314.low4_transfer (Q 4) (Q 5) (hE 4 (by decide)) h4
  exact no_literal_from_phase5 Q h5 hE

theorem no_literal_allowed (Q : Nat → List Nat) (w : Nat) (T : List Nat)
    (hw : w≤2) (hroot : Q 0=[17,4,13,5,w]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hc : w=0 ∨ w=1 ∨ w=2 := by omega
  rcases hc with rfl|rfl|rfl
  · exact no_literal_low Q ⟨[17,4,13,5,0],by decide,T,hroot⟩ hE
  · exact no_literal_low Q ⟨[17,4,13,5,1],by decide,T,hroot⟩ hE
  · exact no_literal_two Q T hroot hE

theorem first228_no_allowed_fifth (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (w : Nat) (T : List Nat)
    (hw : w≤2) : Q (76*k.val) ≠ [17,4,13,5,w]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply no_literal_allowed (fun i => Q (76*k.val+i)) w T hw
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

/-- Whole fourth5 exclusion, with arbitrary suffix and independently indexed lap roots. -/
theorem first228_no_prefix174135 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,5]++T := by
  intro hroot
  obtain ⟨w,u,U,rfl,hw⟩ :=
    N228ClosingPrefix174.first228_prefix174135_residual_shape Q h k T hroot
  exact first228_no_allowed_fifth Q h k w (u::U) hw (by simpa using hroot)
''')
endpoints=['checked'+str(i) for i in range(5)]+['two_checked0','no_literal_from_phase5','no_literal_low','no_literal_two','no_literal_allowed','first228_no_allowed_fifth','first228_no_prefix174135']
parts+=['\n'+''.join('#print axioms '+n+'\n' for n in endpoints)+'end N228RootPrefix174135\n']
body='\n'.join(parts);assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',body)
path=O/'source/lean/P196/N228RootPrefix174135/Basic.lean'
path.parent.mkdir(parents=True,exist_ok=True);assert not path.exists();path.write_text(body)
m={'schema':'p196-whole174135-source-preparation-v1','status':'SOURCE_PREPARED_NOT_COMPILED','new_modules':['P196.N228RootPrefix174135.Basic'],'module_source':str(path),'module_source_sha256':sha(path),'bytes':path.stat().st_size,'endpoint':'N228RootPrefix174135.first228_no_prefix174135','prefix':[17,4,13,5],'roots':[0,76,152],'arbitrary_finite_suffix':True,'equal_roots_assumed':False,'fixed_width_assumed':False,'new_kernel_transition_checks':6,'new_discovery_evaluations':42,'discovery_result_sha256':sha(D/'result.json'),'discovery_journal_sha256':sha(D/'transition_journal.jsonl'),'reused_chains':['N228RootPrefix1741314.low1_transfer through low4_transfer','N228RootPrefix174133.step5 through step11','N228RootPrefix174132.step12 through step22'],'checked_residual_source_git_blob':'ef73aa7c54d2dbe4cb1d98ef0c6b2e507d3cc530','checked_residual_source_sha256':'22fc88d7b40b9d2aeb0de86da35f9a2915032aad70d02905949cf8f20907d2a0','endpoint_audits':endpoints,'Lean_launches':0,'original_queries':0}
(O/'prepared_source.json').write_text(json.dumps(m,indent=2)+'\n');print(json.dumps(m,indent=2))
