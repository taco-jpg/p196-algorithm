"""Read-only review of hosted007's exact changes from accepted hosted006."""
from pathlib import Path
from datetime import datetime, timezone
import ast, hashlib, json, zipfile

ROOT = Path(__file__).resolve().parent.parent
V = ROOT / 'verification'
NEW = V / 'hosted_gate_007_lean_environment'
OLD = V / 'hosted_gate_006_lean_environment'
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def load(p): return json.loads(Path(p).read_text())
checks=[]
def check(name, passed):
    checks.append({'check':name,'passed':bool(passed)})
    if not passed: raise AssertionError(name)
pins={
 'hosted-config.json.txt':'043d960739492f92d3e49213251c072f97ac2f119cb5d3fb8151e889e2e75e3f',
 'hosted_short_bundle_007.py':'659ac57a146a84ab9ad0a985257aec12a9f8b75a7c3e2db89017f2b2c90a2850',
 'research-serotine11-short-bundle-007.yml.txt':'957cb3266cbbad19e8213409c9283f93500db67c453b3637074154e77abaa453',
 'bootstrap-diff-from006.txt':'d15e1c5d6a2a489a1c18d1aa2edf877a509ee655053e0f8f7b91a315ddbaadfb',
 'workflow-diff-from006.txt':'5f2364269542e0c6ccafabbef6fece8ceb15bfea83f6977bbebbaaa04fa938aa'}
for name,want in pins.items(): check('Frozen hosted '+name,sha(NEW/name)==want)
old=load(OLD/'hosted-config.json.txt');new=load(NEW/'hosted-config.json.txt')
check('Original006 config identity',sha(OLD/'hosted-config.json.txt')=='8c1a0ab20e6fd8eb9d64762813d3b444045b79f4230129c4c46bc5b5c43de055')
check('Same original runtime',new['runtime']==old['runtime'])
check('Same finite branch',new['activation_branch']==old['activation_branch'])
check('Same repository',new['repository']==old['repository'])
check('Exactly157 bindings',len(new['dependencies'])==157 and new['accepted_dependency_count']==157)
check('154 prior dependency providers unchanged',len(old['dependencies'])==154 and all(new['dependencies'][k]==v for k,v in old['dependencies'].items()))
check('Seven old archive bindings unchanged',len(old['archives'])==7 and all(new['archives'][k]==v for k,v in old['archives'].items()))
check('Seven original acceptance records unchanged',len(old['acceptance_records'])==7 and new['acceptance_records'][:7]==old['acceptance_records'])
check('Exactly10 records and archives',len(new['acceptance_records'])==len(new['archives'])==10)
manifest=load(V/'short-bundle-007-manifest.json')
check('Exact native manifest',sha(V/'short-bundle-007-manifest.json')=='2aa6313a0673a1237125ad17b1c2ee43d41d8afdc247b4191d2dc0f43cac92c6')
check('Exactly Small then TenMarker', [x['module'] for x in manifest['targets']]==['P196.Direct196Nongrowth.FourZero13IndexFourSmall','P196.Direct196Nongrowth.FourZero13IndexFourTenMarker'])
check('Two types and endpoints',manifest['endpoint_inventory']==manifest['type_inventory'] and len(manifest['endpoint_inventory'])==2)
check('Five intended native processes',manifest['expected_maximum_native_process_count']==5)
check('EarlierPredecessor excluded',all('EarlierPredecessor' not in x for x in list(new['dependencies'])+list(new['targets'])))
for name,item in new['frozen_bundle'].items():
    check('Frozen native '+name,sha(V/item['installed_name'])==item['sha256'])
for row in manifest['targets']:
    check('Target source '+row['module'],sha(row['source_path'])==row['source_sha256'])
    check('Same carrier target '+row['module'],new['targets'][row['module']]['path'].endswith('verification/short-bundle-007-sources/'+row['module'].replace('.','/')+'.lean.txt'))
new_bindings=load(NEW/'added-accepted-provider-bindings.json.txt')
check('Three precise additions',set(new['dependencies'])-set(old['dependencies'])=={x['module'] for x in new_bindings})
local_archives={
 'accepted006':V/'hosted006-run51668595631/original-ci-artifact.zip',
 'r90_marker2':V/'r90-zero-gap-interior-marker2-run51664605023/original-ci-artifact.zip',
 'r90_strip2':V/'r90-zero-gap-interior-strip2-run51665750362/original-ci-artifact.zip'}
dep_rows={x['module']:x for x in manifest['dependencies']}
for binding in new_bindings:
    module=binding['module'];archive=new['archives'][binding['archive']];local=local_archives[binding['archive']]
    check('Original archive identity '+module,sha(local)==archive['sha256']==binding['original_archive_sha256'])
    check('Immutable provider commit '+module,archive['commit']==binding['immutable_commit']=='3c7616a67dde810ff0e0406a8b3c55670f410d71')
    with zipfile.ZipFile(local) as z:
        for kind in ['source','object']:
            check('Original '+kind+' member '+module,hashlib.sha256(z.read(binding[kind+'_member'])).hexdigest()==binding[kind+'_sha256']==dep_rows[module][kind+'_sha256'])
    record=NEW/'accepted-records'/(binding['original_acceptance_record_sha256']+'.json.txt')
    check('Original intake bytes '+module,sha(record)==binding['original_acceptance_record_sha256']==dep_rows[module]['acceptance_record_sha256'])
before=(OLD/'hosted_short_bundle_006.py').read_text()
after=(NEW/'hosted_short_bundle_007.py').read_text()
expected=before.replace('short-bundle-006','short-bundle-007')
changes=[
 ('len(plan["targets"]) != 1 or len(plan["endpoint_inventory"]) != 1','len(plan["targets"]) != 2 or len(plan["endpoint_inventory"]) != 2'),
 ('Single-target endpoint scope changed','Two-target endpoint scope changed'),
 ('"targets": 1, "endpoints": 1','"targets": 2, "endpoints": 2'),
 ('result["native_process_count"] != 3','result["native_process_count"] != 5'),
 ('PASSED_SINGLE_TARGET_AND_EXACT_IMPORTED_AUDIT','PASSED_TWO_TARGETS_AND_EXACT_IMPORTED_AUDIT')]
for a,b in changes:
    check('Scoped bootstrap replacement '+a,a in expected)
    expected=expected.replace(a,b)
check('No other bootstrap byte change',after==expected)
ast.parse(after)
check('Bootstrap parses without import/execution',True)
workflow=(NEW/'research-serotine11-short-bundle-007.yml.txt').read_text()
for marker in ['contents: read','actions: read','persist-credentials: false','if: github.run_attempt == 1','cancel-in-progress: false','LEAN_NUM_THREADS: \'1\'','KERNEL_REPLAY_JOBS: \'1\'','if: always()',new['activation_branch'],pins['hosted-config.json.txt'],pins['hosted_short_bundle_007.py']]:
    check('Workflow retains '+marker,marker in workflow)
check('Workflow exact path trigger',workflow.count('      - .github/workflows/research-serotine11-short-bundle-007.yml')==1)
check('One execution command',workflow.count('--execute')==1)
check('Native review passed independently',load(ROOT/'review/native007_preparation_review_lean_environment_001.json')['status']=='PASS_SOURCE_ONLY_PREPARATION_REVIEW')
record={'schema':'p196-hosted007-root-independent-review-v1','reviewer':'root researcher11',
 'reviewed_at_utc':datetime.now(timezone.utc).isoformat(),'status':'PASS_HOSTED_SOURCE_CONTROL_REVIEW_NATIVE_PENDING',
 'pins':pins,'checks':checks,'check_count':len(checks),'errors':[],
 'native_commands_run':[],'source_targets_accepted':False,
 'scope':'Read-only exact comparison with accepted006, original new dependency ZIPs and receipts, target/native inventories, and complete workflow controls. No runtime restoration or native execution.'}
output=ROOT/'review/hosted007_root_independent_review_001.json'
with output.open('x') as f:json.dump(record,f,indent=2);f.write('\n')
print(json.dumps({'status':record['status'],'checks':len(checks),'path':str(output),'sha256':sha(output)}))
