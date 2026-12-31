"""Read-only D9 fixed2 readiness; compiler/checker/native action count is zero."""
from pathlib import Path
import ast,difflib,importlib.util,json,sys,traceback
sys.dont_write_bytecode=True
W=Path(__file__).resolve().parent
sys.path.insert(0,str(W/'controls'))
spec=importlib.util.spec_from_file_location('d9_preflight_common',W/'controls/common.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
checks=[]
def check(ok,message):
 checks.append(dict(check=message,passed=bool(ok)))
 if not ok:raise RuntimeError(message)
c.need=check
error=None
try:
 check(not (W/'stage/attempts').exists() and not (W/'stage/accepted.json').exists(),'fresh D9 pair uninvoked')
 check(not W.is_symlink() and not any(p.is_symlink() for p in W.rglob('*')),'owned context contains no symlink')
 for p in sorted((W/'controls').glob('*.py')):
  ast.parse(p.read_text());check(True,'Python syntax '+p.name)
 for name in ('prepare_recovery.py','preflight.py','seal_controls.py'):
  ast.parse((W/name).read_text());check(True,'Python syntax '+name)
 c.check_inputs()
 delta=json.loads((W/'controls/control_delta.json').read_bytes())
 runner=(W/'controls/run_fourth_selected.py').read_text();inverse=runner
 check(len(delta['runner_changes'])==4,'four exact runner scope/metadata edits')
 for e in reversed(delta['runner_changes']):
  check(inverse.count(e['after'])==1,'unique runner inverse');inverse=inverse.replace(e['after'],e['before'],1)
 oldrunner=(W/'reference/run_boundary.py').read_text();check(inverse==oldrunner,'whole original runner inverse')
 block=runner[runner.index('    try:\n     text=action'):runner.index('    except BaseException')].encode()
 c.exact(block,delta['complete_four_gate_block']);check(delta['complete_four_gate_block_unchanged'] is True,'complete four proof action bodies literal')
 template=(W/'controls/common.template.py').read_text();common=(W/'controls/common.py').read_text();oldcommon=(W/'reference/common.template.py').read_text()
 check(template.count('__CONFIG_SHA__')==1 and template.replace('__CONFIG_SHA__',c.sha(W/'controls/config.json'))==common,'whole frozen common template derivation')
 check(common[common.index('\ndef check_inputs'):]==oldcommon[oldcommon.index('\ndef check_inputs'):]
       and delta['shared_check_inputs_literal'] is True,'whole original stage input checker literal')
 cinverse=template
 check(len(delta['common_changes'])==20,'twenty precise common scope/schema edits')
 for e in reversed(delta['common_changes']):
  check(cinverse.count(e['after'])==1,'unique common template inverse');cinverse=cinverse.replace(e['after'],e['before'],1)
 check(cinverse==oldcommon,'complete common adaptation inverse')
 for key,path in [('original_runner','reference/run_boundary.py'),('selected_runner','controls/run_fourth_selected.py'),
                  ('original_common_template','reference/common.template.py'),('selected_common_template','controls/common.template.py'),
                  ('selected_common','controls/common.py'),('provider_authority','controls/provider_authority.py'),
                  ('source_peer_binding','controls/source_peer.py')]:c.exact((W/path).read_bytes(),delta[key])
 check(delta['common_diff']==''.join(difflib.unified_diff(oldcommon.splitlines(True),template.splitlines(True),fromfile='originalBoundary/common.template.py',tofile='selectedD9/common.template.py')),'complete adaptation diff literal')
 check(delta['config_sha256']==c.sha(W/'controls/config.json'),'current contract frozen identity')
 check(delta['frozen_provider_record_changes']==0 and delta['additive_parent_count']==3
       and delta['partial_batch_core_qualification_preserved'] is True
       and all(delta[k]==0 for k in ('accepted_dependency_rebuilds','accepted_dependency_replays','native_actions')),'historical/partial-batch/provider boundary')
 plan=json.loads((W/'input/source_packet/dependency_plan.json').read_bytes())
 addition=json.loads((W/'input/additive_parent_join.json').read_bytes())
 check(len(plan['accepted_providers'])==135 and all(c.P['providers'][n]==row for n,row in plan['accepted_providers'].items()),'all135 original accepted rows literal')
 check(len(c.P['providers'])==138 and set(c.P['providers'])-set(plan['accepted_providers'])==set(plan['pending_parents']),'only three now-accepted parent rows appended')
 check(addition['original_pending_labels_preserved'] is True
       and all(j['original_pending_row']==plan['pending_parents'][n] for n,j in addition['parents'].items()),'original pending labels preserved additively')
 check((c.C['fixed_graph_count'],len(c.NAMES),c.C['full_theorem_assertions'],c.C['definition_signatures'],
        c.C['definition_body_assertions'],c.C['axiom_endpoint_count'])==(140,2,4,2,2,6),'fixed2 full4/two-predicate/six-endpoint scope')
 check([plan['contexts'][n]['p196_node_count'] for n in c.NAMES]==[134,140],'exact134/140 source components')
 for name,target in zip(c.NAMES,c.C['targets']):
  frozen=plan['targets'][name]
  for kind in ('source','audit'):check({k:target[kind][k] for k in ('bytes','sha256','git_blob')}=={k:frozen[kind][k] for k in ('bytes','sha256','git_blob')},'complete unchanged D9 '+kind)
  check((target['full_theorem_assertions'],target['definition_signatures'],target['definition_body_assertions'])==(2,1,1),'complete target audit accounting')
 historical=c.C['historical_boundaries']
 for tag in ('fourth','boundary'):
  original=json.loads((W/('input/inherited_'+tag)/'controls/config.json').read_bytes())
  check(historical['inherited_'+tag]==original['historical_boundaries'],'whole inherited '+tag+' qualification literal')
 check(historical['historical_fourth_gate_imputed'] is False and historical['canonical_adoption_imputed'] is False,'no historical gate/adoption upgrade')
 core=c.C['retained_acceptances']['P196.Direct196Overflow.BSixFourteenFifteenBoundary']
 check(core['completion'] is None and not (W/'input/inherited_boundary/stage/completion.json').exists(),'accepted boundary core has no global completion')
 check(addition['parents']['P196.Direct196Overflow.BSixFourteenFifteenBoundary']['qualification']=='FOUR_TARGET_GATES_ACCEPTED_IN_PARTIALLY_FAILED_BATCH_NO_GLOBAL_COMPLETION','partial original batch explicit')
 ready=json.loads((W/'input/runtime_readiness.json').read_bytes())
 check(ready['status']=='EXACT_MANIFEST_PASS_NO_TOOL_EXECUTION' and ready['native_calls']==ready['provider_rebuilds']==ready['provider_replays']==0,'runtime byte inspection only')
except BaseException:
 error=traceback.format_exc()
def rec(p):return dict(relative_path=str(p.relative_to(W)),bytes=p.stat().st_size,sha256=c.sha(p),git_blob=c.git(p.read_bytes()))
files=sorted(p for p in W.rglob('*') if p.is_file() and not p.is_symlink() and '__pycache__' not in p.parts and not str(p.relative_to(W)).startswith('stage/lib/') and p not in (W/'readiness.json',W/'path_map.json',W/'controls/manifest.json'))
report=dict(schema='p196.root105.d9-exact138-preflight.v1',status='PASS_READY_ROOT_ONLY_NATIVE' if error is None else 'FAILED_READONLY_PREPARATION',
 passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),checks=checks,error=error,
 providers=138,graph_count=140,component_nodes=[134,140],targets=2,full_theorems=4,definition_signatures=2,
 definition_body_assertions=2,axiom_endpoints=6,new_planned_actions=8,native_actions=0,
 accepted_dependency_compilations=0,accepted_dependency_replays=0,historical_fourth_gate_imputed=False,
 canonical_adoption_imputed=False,cpu_affinity_claim=None,checked_files=[rec(p) for p in files])
out=W/'readiness.json';assert not out.exists();out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ('checks','checked_files')},indent=2))
if error:raise SystemExit(1)
