#!/usr/bin/env python3
"""Build fixed metadata-only plan/workflow text; do not import or run the driver."""
from pathlib import Path
import ast,difflib,hashlib,json,re
P=Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native/tooling/native11_foundation_prepare_v1')
def sha(b):return hashlib.sha256(b).hexdigest()
def put(name,raw):
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open('xb') as f:f.write(raw)
 assert p.read_bytes()==raw
 return {'path':name,'sha256':sha(raw),'bytes':len(raw)}
def js(name,value):return put(name,(json.dumps(value,indent=2,sort_keys=True)+'\n').encode())
s=(P/'source/hosted_foundation_prepare.py').read_text();tree=ast.parse(s);env={}
def value(n):
 if isinstance(n,ast.Constant):return n.value
 if isinstance(n,ast.Name):return env[n.id]
 if isinstance(n,ast.Dict):return {value(k):value(v) for k,v in zip(n.keys,n.values)}
 if isinstance(n,(ast.List,ast.Tuple,ast.Set)):
  vals=[value(x) for x in n.elts]
  return vals if isinstance(n,ast.List) else tuple(vals) if isinstance(n,ast.Tuple) else set(vals)
 if isinstance(n,ast.BinOp):
  a,b=value(n.left),value(n.right)
  if isinstance(n.op,ast.Add):return a+b
  if isinstance(n.op,ast.Mult):return a*b
  if isinstance(n.op,ast.Pow):return a**b
 raise ValueError(ast.dump(n))
for n in tree.body:
 if isinstance(n,ast.FunctionDef):break
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name):
  env[n.targets[0].id]=value(n.value)
plan={key:env[name] for key,name in [('schema','SCHEMA'),('repository','REPO'),('branch','BRANCH'),
 ('workflow_path','WORKFLOW'),('helpers','HELPERS'),('artifacts','ARTIFACTS'),('source','SOURCE_BINDING'),
 ('original_intake','ORIGINAL_INTAKE'),('accepted_input','ACCEPTED'),('foundation','FOUNDATION'),('limits','LIMITS')]}
plan['binding_status']='FROZEN_READY'
plan['runner']={'path':env['C11']+'/hosted_foundation_prepare.py','sha256':sha(s.encode()),'bytes':len(s.encode())}
assert set(plan)==env['PLAN_KEYS']
descriptor=js('plan.json',plan)
old=(P/'history/workflow.7f878.yml').read_text();wf=old;edits=[]
def change(a,b,label,count=None):
 global wf
 actual=wf.count(a);assert actual>0 and (count is None or actual==count),(label,actual)
 wf=wf.replace(a,b);edits.append({'label':label,'old':a,'new':b,'count':actual})
change('name: E8 original native10 prefix metadata intake','name: E8 native11 foundation source preparation','workflow title',1)
change('e8-native10-prefix-intake','e8-native11-foundation-prepare','distinct workflow branch, paths, root and artifact identities')
change('research/ci/e8_native10_prefix_intake_v1','research/ci/e8_native11_foundation_prepare_v1','new control prefix')
change('  original-prefix-intake:\n','  foundation-prepare:\n','job key',1)
change("=='original-prefix-intake'","=='foundation-prepare'",'preflight job identity',1)
change('e8-prefix-intake-source','e8-foundation-prepare-source','isolated source checkout identity')
change('hosted_prefix_intake.py','hosted_foundation_prepare.py','new reviewed driver filename')
change('PREFIX_PLAN_SHA256','FOUNDATION_PLAN_SHA256','plan environment key')
change('PREFIX_ROOT','FOUNDATION_ROOT','owned work-root environment key')
change('7574e64550a1dbfa59fb6a26fb829d3eac840c9b55cc8d540c3831e0350acb29',"'"+descriptor['sha256']+"'",'exact plan pin as quoted YAML scalar',1)
change('Restore the exact existing516 parent and source bundle','Restore the exact existing615 intake and original source bundle','restore description',1)
change('Validate original99 passed targets through unchanged b00','Compose existing D3 certificates and stage the reviewed foundation','prepare description',1)
change('        id: intake\n','        id: prepare\n','prepare step ID',1)
change('hosted_foundation_prepare.py" intake ','hosted_foundation_prepare.py" prepare ','prepare phase argv',1)
change('Preserve actual successor through unchanged delta transport','Validate metadata and freeze the actual pending source bundle','freeze description',1)
change('        id: pack\n','        id: freeze\n','freeze step ID',1)
change('hosted_foundation_prepare.py" pack ','hosted_foundation_prepare.py" freeze ','freeze phase argv',1)
change('Upload intake metadata and complete successor transport','Upload original intake metadata and complete source preparation evidence','main preservation description',1)
start=wf.index('          path: |\n',wf.index('      - name: Upload original'))
end=wf.index('      - name: Preserve incomplete successor',start)
new_paths='''          path: |
            ${{ runner.temp }}/e8-native11-foundation-prepare/evidence/**
            ${{ runner.temp }}/e8-native11-foundation-prepare/accepted615/RESTORATION_ACTION.json
            ${{ runner.temp }}/e8-native11-foundation-prepare/accepted615/RESTORATION_FAILURE.json
            ${{ runner.temp }}/e8-native11-foundation-prepare/accepted615/intake/source_pins.json
            ${{ runner.temp }}/e8-native11-foundation-prepare/accepted615/intake/intake_receipt.json
            ${{ runner.temp }}/e8-native11-foundation-prepare/accepted615/intake/modules.json
            ${{ runner.temp }}/e8-native11-foundation-prepare/d3_stage/**
            ${{ runner.temp }}/e8-native11-foundation-prepare/foundation_bundle/**
            ${{ runner.temp }}/e8-native11-foundation-prepare/staging/**
            ${{ runner.temp }}/e8-native11-foundation-prepare/freeze/**
'''
change(wf[start:end],new_paths,'always preserve all actual metadata, source outputs and freeze history',1)
change('Preserve incomplete successor if packing failed','Preserve partial source checkout if preparation or freeze failed','failure preservation description',1)
change("if: always() && steps.intake.outcome != 'skipped' && steps.pack.outcome != 'success'",
       "if: always() && steps.prepare.outcome != 'skipped' && steps.freeze.outcome != 'success'",'failure preservation condition',1)
fallback='''          path: |
            ${{ github.workspace }}/e8-foundation-prepare-source/research/ci/e8_prefix_certificate_recovery/native11*
            ${{ github.workspace }}/e8-foundation-prepare-source/research/ci/e8_prefix_certificate_recovery/gate_native_depth4_partition_v2.py
            ${{ github.workspace }}/e8-foundation-prepare-source/research/ci/e8_prefix_certificate_recovery/intake_native_depth4_partition_v2.py
            ${{ github.workspace }}/e8-foundation-prepare-source/research/ci/e8_prefix_certificate_recovery/depth4_literal_partition_v1/**
            ${{ github.workspace }}/e8-foundation-prepare-source/research/checkpoints/e8-prefix-certificate-recovery/evidence/native11_foundation/**
            ${{ github.workspace }}/e8-foundation-prepare-source/research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/RankDataRecovered/Depth4.lean
            ${{ github.workspace }}/e8-foundation-prepare-source/research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/RankDataRecovered/Depth4LiteralChunks/**
            ${{ github.workspace }}/e8-foundation-prepare-source/research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/RangeAssemblies/DepthThreeSource.lean
            ${{ github.workspace }}/e8-foundation-prepare-source/research/checkpoints/e8-prefix-certificate-recovery/sources/P196/NeutralNineCap/RangeAssemblies/DepthThreeSource/Grouped/**
'''
change('          path: ${{ runner.temp }}/e8-native11-foundation-prepare/prefix_intake/**\n',fallback,'partial-source retention without full restored intake upload',1)
change('Record actual archive identity and original-intake outcome','Record actual archive identity and source preparation outcome','terminal description',1)
change('INTAKE_OUTCOME','PREPARE_OUTCOME','prepare outcome names')
change('PACK_OUTCOME','FREEZE_OUTCOME','freeze outcome names')
change('${{ steps.intake.outcome }}','${{ steps.prepare.outcome }}','prepare outcome expressions')
change('${{ steps.pack.outcome }}','${{ steps.freeze.outcome }}','freeze outcome expressions')
change("d['ACTUAL_ARTIFACT_ID'].isdigit()","bool(re.fullmatch(r'[1-9][0-9]*',d['ACTUAL_ARTIFACT_ID']))",'require a positive artifact ID',1)
change('ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS','FOUNDATION_SOURCE_PREPARATION_AND_PRESERVATION_PASS','source-only terminal status')
change("proof_actions=0,runtime_downloads=0,original_native10_retried=False,p196_status='UNDECIDED'",
       "proof_actions=0,runtime_downloads=0,original_native10_retried=False,original_intake_main_calls=0,new_targets_uncompiled=True,new_acceptance_claimed=False,p196_status='UNDECIDED'",'explicit no-new-acceptance terminal scope',1)
change('Original prefix intake status: ','Foundation source preparation status: ','summary label',1)
change('Require completed original intake and preserved transport','Require completed source preparation and preserved actual bundle','final required outcomes description',1)
inverse=wf
for edit in reversed(edits):
 assert inverse.count(edit['new'])==edit['count'],(edit['label'],inverse.count(edit['new']),edit['count'])
 inverse=inverse.replace(edit['new'],edit['old'])
assert inverse==old
workflow=put('workflow.yml',wf.encode())
js('WORKFLOW_EXACT_REPLACEMENTS.json',edits)
put('workflow.7f878_to_foundation.diff',''.join(difflib.unified_diff(old.splitlines(True),wf.splitlines(True),fromfile='original.7f878.yml',tofile='foundation.workflow.yml')).encode())
blocks=re.findall(r"          python3 - <<'PY'\n(.*?)\n          PY",wf,re.S)
for i,block in enumerate(blocks):
 lines=block.splitlines();assert all(line.startswith('          ') for line in lines)
 ast.parse('\n'.join(line[10:] for line in lines))
assert len(blocks)==3
assert wf.count('timeout --signal=TERM --kill-after=30s 1260s python3')==3
assert wf.count('actions/checkout@11d5960a326750d5838078e36cf38b85af677262')==2
assert wf.count('actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02')==3
js('WORKFLOW_SOURCE_CHECKS.json',{'status':'SOURCE_ONLY_STATIC_CHECKS_PASS_NOT_INVOKED',
 'workflow':workflow,'plan':descriptor,'exact_inverse_restores_7f878':True,'replacement_groups':len(edits),
 'embedded_python_ast_count':len(blocks),'phase_wall_seconds':1260,'external_term_grace_seconds':30,
 'job_minutes':100,'three_phase_max_minutes':66,'maximum_listed_step_minutes':93,
 'checkout_source_nonshallow':True,'original_action_pins_unchanged':True,'workflow_invocations':0})
print(json.dumps({'plan':descriptor,'workflow':workflow,'status':'SOURCE_TEXT_ONLY_NO_INVOCATION'},sort_keys=True))
