from pathlib import Path
import hashlib,json
p=Path('/workspace/scratch/ee28969dc423/research/third_coefficient_constraint')
src=p/'P196/NeutralNineCap/EightBulkThirdCoefficientMismatch.lean.txt'
ctx='''import P196.NeutralNineCap.EightBulkThirdCoefficientMismatch

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkPrefixReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

'''
cases='''      (c+beta)/10 ≠ e ∧
        ((e=0 ∧ 10≤c+beta ∧ 9≤c ∧ (c=9 → beta=1)) ∨
         (e=1 ∧ c+beta<10 ∧ c≤9 ∧ (c=9 → beta=0)))'''
specs=[
('periodic_prefix_walk_lap_third_constraint','''(j k : Nat) (P : Nat → List Nat) (b : Nat → Nat)
    (hwalk : PeriodicPrefixWalk 3 k P b)''','''∃ t : Fin 23,
      let q := 304*j+t.val
      let c := (P q).getLast?.getD 0
      let beta := b q
      let e := (rightFrameAt q).highIn
'''+cases,'j k P b hwalk'),
('returning_lap_third_constraint','''(j k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 3≤(R 0).length)''','''∃ t : Fin 23,
      let q := 304*j+t.val
      let c := (((R (q%(304*k))).take 3).getLast?.getD 0)
      let e := (rightFrameAt q).highIn
      let beta := exitCarry ((R (q%(304*k))).drop 3).reverse e
'''+cases,'j k R hk h hwidth'),
('returning_original_lap_third_constraint','''(j k : Nat) (R : Nat → List Nat) (hk : 0<k) (hj : j<k)
    (h : NeutralNineCap.EightBulkMass.ReturningRightCaps (304*k) R)
    (hwidth : 3≤(R 0).length)''','''∃ t : Fin 23,
      let q := 304*j+t.val
      let c := (((R q).take 3).getLast?.getD 0)
      let e := (rightFrameAt q).highIn
      let beta := exitCarry ((R q).drop 3).reverse e
'''+cases,'j k R hk hj h hwidth')]
(p/'audits').mkdir(exist_ok=True)
entries=[];blocks=[]
for i,(name,args,typ,call) in enumerate(specs):
 endpoint='NeutralNineCap.EightBulkThirdCoefficientMismatch.'+name
 block=f'example {args} :\n    {typ} := by\n  exact {endpoint} {call}\n\n#print axioms {endpoint}\n'
 path=p/'audits'/f'endpoint{i:02d}.lean.txt';path.write_text(ctx+block)
 entries.append({'endpoint':endpoint,'binders':args,'expected_type_expanded':typ,'source':str(path.relative_to(p)),'source_sha256':hashlib.sha256(path.read_bytes()).hexdigest(),'bytes':path.stat().st_size,'status':'UNCOMPILED'})
 blocks.append(block)
group=p/'audits/group00.lean.txt';group.write_text(ctx+'\n'.join(blocks))
manifest={'schema':'p196-third-coefficient-three-expanded-type-audits-v1','status':'UNCOMPILED_SOURCE_ONLY','source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'source_bytes':src.stat().st_size,'endpoints':entries,'groups':[{'source':str(group.relative_to(p)),'sha256':hashlib.sha256(group.read_bytes()).hexdigest(),'bytes':group.stat().st_size,'endpoint_count':3}],'expanded_InletConstraint':True,'native_processes_launched':0,'proof_credit':0,'planned_stages':3}
(p/'audit_manifest.json').write_text(json.dumps(manifest,indent=2,sort_keys=True)+'\n')
checkpoint=json.loads((p/'checkpoint.json').read_text());checkpoint['source_sha256']=manifest['source_sha256'];checkpoint['source_bytes']=manifest['source_bytes'];checkpoint['audit_manifest_sha256']=hashlib.sha256((p/'audit_manifest.json').read_bytes()).hexdigest()
(p/'checkpoint.json').write_text(json.dumps(checkpoint,indent=2,sort_keys=True)+'\n')
print(json.dumps({'source':manifest['source_sha256'],'bytes':manifest['source_bytes'],'audits':checkpoint['audit_manifest_sha256'],'group':manifest['groups'][0],'checkpoint':hashlib.sha256((p/'checkpoint.json').read_bytes()).hexdigest()}))
