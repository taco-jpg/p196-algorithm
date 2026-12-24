"""Metadata-only preflight; no process or network spawning."""
from pathlib import Path
import ast,hashlib,json,sys,tempfile
R=Path(__file__).resolve().parent;P=R/'packet'
O=R.parent/'manager88-k1-window-retention/word_run_51667777737/extracted'
def deny(e,a):
    if e in {'subprocess.Popen','os.system','os.posix_spawn','os.fork','os.forkpty','os.exec','socket.connect'}:raise RuntimeError('PREFLIGHT_FORBIDS_PROCESS_OR_NETWORK')
sys.addaudithook(deny);sys.dont_write_bytecode=True
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,v):p.write_text(json.dumps(v,indent=2,sort_keys=True)+'\n')
checks=[]
def check(n,ok):
    if not ok:raise RuntimeError(n)
    checks.append(n)
c=json.loads((P/'manifest.json').read_text())
check('exact manifest',sha(P/'manifest.json')=='4b222389871487cac5b6bad1dbe5b44259622aab97252cf8be43ad221cb2d6ba')
check('exact controller',sha(P/'gate.py')=='7df611b8ac226e7d54e4a55fb14f73585748192ccc094686244fbd71afb1a6a2')
check('exact dependency adapter',sha(P/'loaded_dependencies.py')=='c9a56347cc294449de6cb3d1aa56d5c552718205b2792e1ea4023e55054287a9')
check('exact workflow',sha(R/'workflow.yml.txt')=='bbd30056b5468103b637cf6da90b86faf1861d4396634405403649a5c2bc8aa1')
for n,h in c['controls'].items():check('control '+n,sha(P/n)==h);ast.parse((P/n).read_text())
for n,h in c['input_files'].items():check('frozen input '+n,sha(P/n)==h)
publication=json.loads((R/'PUBLICATION_MAP.json').read_text())
check('exact successor parent',publication['expected_parent']==c['publication_parent']=='fea18376880f5d97d01a27991d3c26cb6f812398')
for f in publication['files']:
    p=R/f['local'];check('publication '+f['local'],p.stat().st_size==f['bytes'] and sha(p)==f['sha256'])
sys.path.insert(0,str(P))
import gate
from loaded_dependencies import inspect_six,load_six,MODULES
gate.validate_packet(c,P)
check('frozen source and actual terminal predecessor accepted',True)

paths={n:O/'dependencies'/f for n,f in [('root7','root7.tar.gz'),('own','own.zip'),('nat12','nat12.zip')]}
origin=O.parent/'original_artifact.zip'
report=inspect_six(origin,c,paths)
check('exact selected six modules',report['project_modules']==MODULES)
check('six original source-object identities',report['modules']==c['expected_dependency_bindings'])
save(R/'ORIGINAL_SIX_PREFLIGHT.json',report)
class LocalOriginal:
    def archive(self,name):
        if name!='original_word_artifact':raise RuntimeError('UNEXPECTED_ARCHIVE')
        return origin
with tempfile.TemporaryDirectory(prefix='loaded11-metadata-',dir=R) as tmp:
    work=Path(tmp)/'work';work.mkdir();out=Path(tmp)/'evidence';out.mkdir()
    hydrated=load_six(LocalOriginal(),c,work,out)
    check('metadata hydration agrees with independently read origin',hydrated==report)
    gate.stage_target(c,P,work,out)
    check('exactly six installed dependency objects',{str(p.relative_to(work)) for p in work.rglob('*.olean')}=={m.replace('.','/')+'.olean' for m in MODULES})
    check('exactly seven project sources',{str(p.relative_to(work)) for p in work.rglob('*.lean') if p.name!='ImportedAudit.lean'}=={m.replace('.','/')+'.lean' for m in MODULES+[gate.MODULE]})
    check('no preexisting target object',not (work/(gate.MODULE.replace('.','/')+'.olean')).exists())
    for d in c['expected_dependency_bindings']:
        stem=d['module'].replace('.','/')
        check('hydrated source '+d['module'],sha(work/(stem+'.lean'))==d['source_sha256'])
        check('hydrated object '+d['module'],sha(work/(stem+'.olean'))==d['object_sha256'])
    check('new source staged exactly',sha(work/(gate.MODULE.replace('.','/')+'.lean'))==gate.SOURCE_SHA)
    check('full audit staged exactly',sha(work/'ImportedAudit.lean')==gate.AUDIT_SHA)
tree=ast.parse((P/'gate.py').read_text())
cls=next(n for n in tree.body if isinstance(n,ast.ClassDef) and n.name=='Gate')
method=next(n for n in cls.body if isinstance(n,ast.FunctionDef) and n.name=='run_loaded11')
calls=[n for n in ast.walk(method) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='stage']
calls.sort(key=lambda n:n.lineno)
check('exactly three new native stage calls',len(calls)==3)
check('compile replay full-audit order',[ast.literal_eval(n.args[0]) for n in calls]==['01-compile','02-replay','03-imported-audit'])
check('stage kinds remain compile replay audit',[ast.literal_eval(n.args[2]) for n in calls]==['compile','replay','audit'])
check('no inherited broad gate invocation',not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr in {'run','module_audit'} for n in ast.walk(method)))
check('all stages target same new producer',all(isinstance(n.args[3],ast.Name) and n.args[3].id=='MODULE' for n in calls))
workflow=(R/'workflow.yml.txt').read_text()
check('workflow binds frozen manifest',c is not None and '4b222389871487cac5b6bad1dbe5b44259622aab97252cf8be43ad221cb2d6ba' in workflow)
check('same finite75 route',publication['branch']=='research/serotine75-k1-pairsum-verify-20261224' and publication['branch'] in workflow)
check('Loaded11-only new workflow','loaded11-gate' in workflow and 'word40-audit-gate' not in workflow)
check('always retained evidence','always()' in workflow and 'actions/upload-artifact@' in workflow)
check('workflow publication entry',sum(x['destination']=='.github/workflows/serotine75-k1-pairsum.yml' for x in publication['files'])==1)
check('complete 23-file publication',len(publication['files'])==23 and len({x['destination'] for x in publication['files']})==23)
check('historical Norm policy qualification retained','Norm' in c['historical_qualification'] and 'warningAsError' in c['historical_qualification'])
receipt={'status':'PASS_METADATA_ONLY_NOT_NATIVE_VERIFICATION','checks':checks,'check_count':len(checks),'manifest_sha256':sha(P/'manifest.json'),'controller_sha256':sha(P/'gate.py'),'dependency_adapter_sha256':sha(P/'loaded_dependencies.py'),'workflow_sha256':sha(R/'workflow.yml.txt'),'publication_map_sha256':sha(R/'PUBLICATION_MAP.json'),'preflight_script_sha256':sha(Path(__file__)),'native_plan_sha256':sha(R/'NATIVE_PLAN.json'),'selected_modules':MODULES,'dependency_source_object_pairs':report['modules'],'source_sha256':gate.SOURCE_SHA,'original_audit_sha256':gate.ORIGINAL_AUDIT_SHA,'executed_audit_sha256':gate.AUDIT_SHA,'publication_parent':c['publication_parent'],'native_processes_started':0,'runtime_downloads':0,'runtime_copies':0,'remote_mutations':0,'process_and_network_guard_active':True,'native_stage_count_planned':3,'old_native_stages_planned':0,'mathematical_acceptance':False,'original_decimal_196_status':'UNDECIDED'}
save(R/'PREFLIGHT.json',receipt)
print(json.dumps({k:receipt[k] for k in ['status','check_count','manifest_sha256','controller_sha256','workflow_sha256','native_processes_started','runtime_downloads']}))

