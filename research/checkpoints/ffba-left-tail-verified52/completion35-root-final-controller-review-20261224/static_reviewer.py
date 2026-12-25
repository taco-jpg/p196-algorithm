from pathlib import Path
import ast,hashlib,json,re,fnmatch
R=Path(__file__).parent;P=R/'controller35_review_inputs';S=Path('/workspace/scratch/ffba608bf883/provenance/completion35_assembly/frozen');I=Path('/workspace/scratch/ffba608bf883/p196-runtime/accepted488-preparation/frozen')
O=R/'controller35_root_review';O.mkdir(exist_ok=True);checks=[]
def sha(x):return hashlib.sha256(x).hexdigest()
def check(n,b):
 checks.append({'name':n,'pass':bool(b)})
 assert b,n
def obj(p):return json.loads(p.read_text())
packet=obj(R/'controller35_current_packet.json');files=packet['files'];control=json.loads(files['control_manifest.json']);rows=control['files'];prefix='research/checkpoints/ffba-left-tail-verified52/'
check('exact_input_count',len(rows)==len({r['path'] for r in rows})==1574)
parts={'source':0,'intake':0,'control':0,'downloader':0}
for r in rows:
 n=r['path'];rel=n.removeprefix(prefix)
 if rel.startswith('completion35-source-20261224/'):
  b=(S/rel.split('/',1)[1]).read_bytes();parts['source']+=1
 elif rel.startswith('accepted488-intake-controls-20261224/'):
  b=(I/rel.split('/',1)[1]).read_bytes();parts['intake']+=1
 elif rel.startswith('completion35-hosted-20261224/'):
  b=files[rel.split('/',1)[1]].encode();parts['control']+=1
 elif rel=='accepted222-artifact-inventory-preparation-20261224/inventory.py':
  b=(R/'pinned_inventory.py').read_bytes();parts['downloader']+=1
 else:raise AssertionError(n)
 check('input:'+n,len(b)==r['bytes'] and sha(b)==r['sha256'])
 if n.endswith('.py'):ast.parse(b)
check('input_partition',parts=={'source':633,'intake':932,'control':8,'downloader':1})
runner=files['completion35_runner.py'];baseline=files['baseline_completion13_runner.py'];cfg=obj(I/'cohort_binding.json');oldpath=cfg['cohort']['files']['original_controller.py']['member'];old=(I.parent/'actual_metadata/recovered'/oldpath).read_text()
def funcs(s):return {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
f0,f1,f2=funcs(baseline),funcs(old),funcs(runner);check('same_function_set',set(f0)==set(f1)==set(f2))
for n in ['gate_targets','read_plan','main']:check('protected:'+n,f0[n]==f1[n]==f2[n])
cs=obj(R/'controller35_literal_constants.json');manifest=obj(S/'manifest.json');agg=obj(S/'source_interface_review.json')
check('full_target_rows',cs['REVIEWED_TARGET_ROWS']==manifest['targets'])
check('review_projection',[{k:r[k] for k in ['module','source_path','target_source_path','source_sha256','source_utf8_bytes','imports','endpoints']} for r in cs['REVIEWED_TARGET_ROWS']]==agg['source_bindings'])
check('scope_context',cs['TARGET_SCOPE']==manifest['scope'] and cs['ACCEPTED_CONTEXT']==manifest['accepted_context'])
for k,n in [('INTAKE_REVIEW_SHA','intake_independent_review.json'),('SOURCE_REVIEW_SHA','source_interface_review.json'),('SOURCE_TREE_BINDING_SHA','source_tree_binding.json')]:check('literal_pin:'+k,cs[k]==sha(files[n].encode()))
check('adapter_pin',cs['INTAKE_ADAPTER_SHA']==sha((I/'intake_reuse488.py').read_bytes()))
check('manifest_registry_pins',cs['MANIFEST_SHA']==sha((S/'manifest.json').read_bytes()) and cs['REGISTRY_SHA']==sha((S/'registry.json').read_bytes()))
check('source_commit_tree',cs['SOURCE_COMMIT']=='860e1a9a6b382c32df2dca724d3d46527529ced2' and cs['SOURCE_TREE']=='d4e3ecd851f8734756d364d87686f3b6d84d66d8')
wf=files['workflow.yml.txt'];blocks=[]
for m in re.finditer(r"(?m)^([ ]+)python3 - <<'PY'\n",wf):
 end=wf.find('\n'+m.group(1)+'PY',m.end());check('python_block_end',end>=0)
 import textwrap
 text=textwrap.dedent(wf[m.end():end]);ast.parse(text);blocks.append(text)
check('five_python_blocks',len(blocks)==5)
check('manifest_workflow_pin',sha(files['control_manifest.json'].encode()) in blocks[0])
check('unchanged_runtime_shape',wf.count('        if: always()\n')==2 and 'continue-on-error' not in wf and 'timeout-minutes: 360' in wf and 'timeout-minutes: 330' in wf)
check('preflight_before_archive',wf.index('Validate the exact source and controller interfaces before intake')<wf.index('Download the original partially successful completion34 artifact'))
check('one_exact_original_artifact','"id":17852346797' in blocks[1] and '496036075' in blocks[1] and '7c2ef9d240a5281231fe24d728afd8b1201cf504439ef26fc1255508297ec599' in blocks[1])
check('explicit_branch',"'on':\n  push:\n    branches:\n      - research/ffba-completion35-20261224\n" in wf)
check('protected_checker_commit','e11f65c651edd58d68ba260015d2bfde5102cd7f' in wf and 'leanprover/lean4:v4.19.0' in wf)
check('always_receipt_preservation','BEGIN_FULL_RECEIPT ' in blocks[-1] and 'END_FULL_RECEIPT ' in blocks[-1] and 'static_review_validation.json' in blocks[-1])
yaml_parsed=False
try:
 import yaml
 y=yaml.safe_load(wf);yaml_parsed=True;check('yaml_branch',y['on']['push']['branches']==['research/ffba-completion35-20261224']);check('yaml_permissions',y['permissions']=={'contents':'read','actions':'read'})
except ModuleNotFoundError:pass
oldtr=obj(I/'supplemental_git_evidence/activation34/workflow_trigger_review.json');matches=[]
for r in oldtr['records']:
 ps=r['push_branches'];hit=any(fnmatch.fnmatchcase('research/ffba-completion35-20261224',p) for p in ps)
 check('old_workflow_nonmatch:'+r['name'],not hit)
 if hit:matches.append(r['name'])
check('old45_no_match',len(oldtr['records'])==45 and not matches)
report={'schema':'p196-completion35-root-current-controller-review/v1','status':'PASS_STATIC_CURRENT_CONTROLLER_SOURCE_INTAKE_AND_WORKFLOW','checks':len(checks),'all_pass':True,'input_files':1574,'input_partition':parts,'protected_functions_exact_to13_and34':['gate_targets','read_plan','main'],'full29_provenance_rows_match':True,'seven_field_projection_matches':True,'workflow_python_blocks':5,'yaml_parser_executed':yaml_parsed,'old_workflow_selectors_checked':45,'only_expected_activation_workflow':'ffba-completion35.yml','pins':{n:sha(files[n].encode()) for n in ['completion35_runner.py','validate_static.py','control_manifest.json','workflow.yml.txt','source_tree_binding.json','intake_independent_review.json']},'adapter_imported_in_this_review':False,'full_intake_calls':0,'compiler_calls':0,'checker_calls':0,'p196_decided':False,'actual_final_publication':'PENDING_AUTHOR_ATTACHMENT','local_static_execution':'PENDING_FINAL_PUBLICATION'}
(O/'review.json').write_text(json.dumps(report,indent=2)+'\n');(O/'checks.json').write_text(json.dumps(checks,indent=2)+'\n');print(json.dumps(report,indent=2))
