#!/usr/bin/env python3
"""Exact six imported expected-type/axiom audits for the existing successor control."""
from pathlib import Path
import hashlib,json,re
P=Path('/workspace/scratch/ee28969dc423/evidence/accepted_successor6_preparation')
source=P/'revisions/guard_unfold001/EightBulkAcceptedSuccessorCounterexample.lean.txt'
s=source.read_bytes();assert hashlib.sha256(s).hexdigest()=='6912d8640614065f10e2ed6dd490d4172b972602231b46370e7eace01720c297'
module='P196.NeutralNineCap.EightBulkAcceptedSuccessorCounterexample'
ns='NeutralNineCap.EightBulkAcceptedSuccessorCounterexample'
cases=[
('complete_widths_and_target_bound','wideP.length=2 ∧ wideQ.length=2 ∧ wideR.length=2 ∧\n  bounded (word 2++wideR)'),
('first_complete_guarded_step','CompleteGuardedStep 2 firstPhase wideP wideQ'),
('physical_successor','Accept (rightFrameAt secondPhase.val)\n  (word secondPhase.val++wideQ) (word 2++wideR)'),
('first_terminal_equality_fails','¬TerminalEquation firstPhase wideP wideQ'),
('first_source_has_no_accepted_target','∀ (Z : List Nat),\n  ¬Accept (rightFrameAt firstPhase.val) (word firstPhase.val++wideP) Z'),
('not_accepted_successor_terminal_forcing','¬AcceptedSuccessorTerminalForcing')]
assert re.findall(r'^theorem\s+(\w+)',s.decode(),re.M)==[n for n,_ in cases]
header='import '+module+'\n\nnamespace '+ns+'\n\nopen N152CarrySeparation N152CarrySeparation.NeutralRunInverse\nopen N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\nopen NeutralNineCap.EightBulkRotation\nopen NeutralNineCap.EightBulkTwoStepTerminalCounterexample\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 20000\n\n'
footer='\nend '+ns+'\n'
rows=[]
for i,(name,typ) in enumerate(cases):
 text=header+'example :\n  '+typ+' :=\n  @'+ns+'.'+name+'\n\n#print axioms '+ns+'.'+name+'\n'+footer
 p=P/'audits'/('endpoint%02d.lean.txt'%i);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(text.encode())
 rows.append({'endpoint':ns+'.'+name,'expected_type':typ,'source':str(p.relative_to(P)),'source_sha256':hashlib.sha256(text.encode()).hexdigest(),'bytes':len(text.encode()),'status':'UNCOMPILED'})
groups=[]
for i in range(2):
 text=header
 for name,typ in cases[3*i:3*i+3]:text+='example :\n  '+typ+' :=\n  @'+ns+'.'+name+'\n\n#print axioms '+ns+'.'+name+'\n\n'
 text+=footer;p=P/'audits'/('group%02d.lean.txt'%i);p.write_bytes(text.encode())
 groups.append({'source':str(p.relative_to(P)),'sha256':hashlib.sha256(text.encode()).hexdigest(),'bytes':len(text.encode()),'endpoints':[ns+'.'+n for n,_ in cases[3*i:3*i+3]],'status':'UNCOMPILED'})
j={'schema':'p196-existing-successor-six-exact-audit-preparation-v1','status':'SOURCE_ONLY_PENDING_REAL_DEPENDENCY_ACCEPTANCE',
 'source_sha256':hashlib.sha256(s).hexdigest(),'module':module,'endpoints':rows,'groups':groups,'dependency_module':'P196.NeutralNineCap.EightBulkCompleteWidthContinuationV2','accepted_dependency_source_sha256':None,'accepted_dependency_object_sha256':None,
 'dependency_admission':'Require actual complete V2 acceptance and exact source/object/imported31 receipts; neither failed da454 nor source-only8626 is an accepted import.',
 'native_stages_planned':4,'native_processes_launched':0,'proof_credit':0,'old_witness_computation_reruns':0,'same_complete_middle_row_preserved':True}
p=P/'explicit_audit_manifest.json';p.write_text(json.dumps(j,indent=2,sort_keys=True)+'\n')
print(json.dumps({'audit_manifest_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'explicit_endpoints':6,'group_count':2,'native_processes_launched':0},indent=2))
