"""Hosted LoadedTables11: six original imports, one compile, one replay, one full audit."""
from pathlib import Path
import argparse,json,os,re,shutil,signal,sys
from base_gate import Gate as OriginalGate,restore,save,ALLOWED
from runtime_inputs import Inputs,check,digest,now,relative
from loaded_dependencies import load_six,MODULES
MODULE='P196.K1WindowRetention.LoadedTables'
SOURCE_SHA='39803ef46b40b1b6bc87d6b54be4017af669a444377dd8815303fcbe18daf84d'
ORIGINAL_AUDIT_SHA='de29f53902023f5e75657fcaf561d52233575be6147848f59ddc1078ceebf72b'
AUDIT_SHA='42a58e204bcb91c342baaf4e74a6408f6e495717499c3b4cb7e3f6332edd8cdf'
FLAGS=['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
def require(ok,message):
    if not ok:raise RuntimeError(message)
def validate_packet(c,packet):
    require(c['schema']=='p196-r88-loaded11-hosted-gate-v1' and c['target']['module']==MODULE
      and c['target']['sha256']==SOURCE_SHA and c['native_stage_count']==3
      and c['dependency_compilations']==c['dependency_replays']==0,'Frozen Loaded11 scope differs')
    p=c['policy']
    require(p['stage_wall_seconds']==30 and p['memory_bytes']==2147483648 and p['threads']==1
      and set(p['allowed_axioms'])==ALLOWED and c['whole_native_wall_seconds']==120,'Resource or axiom policy differs')
    for name,want in c['controls'].items():check(packet/relative(name),want)
    for name,want in c['input_files'].items():check(packet/relative(name),want)
    source=(packet/c['target']['source_path']).read_text()
    require(not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',source),'Prohibited producer token')
    require(re.findall(r'(?m)^import\s+([\w.]+)\s*$',source)==c['target']['imports'],'Target imports differ')
    ends=c['endpoints'];printed=re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',source)
    printed=[n if n.startswith(MODULE+'.') else MODULE+'.'+n for n in printed]
    require(len(ends)==len(set(ends))==11 and printed==ends,'Eleven exact endpoints required')
    original=packet/c['audit']['source_path'];executed=packet/c['audit']['executed_source_path']
    check(original,ORIGINAL_AUDIT_SHA);check(executed,AUDIT_SHA);text=original.read_text()
    require(len(re.findall(r'(?m)^example\b',text))==11
      and re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',text)==ends
      and executed.read_bytes()==original.read_bytes()+('\n'+''.join('#check @'+n+'\n' for n in ends)).encode(),
      'Complete intended audit differs')
    previous=c['predecessor']
    require(previous['run_id']==51675599017
      and previous['source_commit']=='5b4529fbf59b900c9fbb9fc08de9dd00cdd3e258'
      and previous['evidence_commit']=='b9316db0e3e1ce6e42d0f319f0e89e248a1b7197','Wrong terminal predecessor')
    result=json.loads((packet/'prerequisite/result.json').read_text())
    stage=json.loads((packet/'prerequisite/imported-audit.json').read_text())
    workflow=json.loads((packet/'prerequisite/workflow-outcomes.json').read_text())
    require(result['status']=='PASSED_FINAL40_EXPECTED_CONTRACTS_AND_AXIOMS'
      and result['carrier_commit']==previous['source_commit'] and result['allocation']=='github-actions:51675599017:1'
      and result['native_processes_started']==result['stages']==1
      and all(result[k]==0 for k in ['producer_compilations','producer_replays','dependency_compilations','dependency_replays'])
      and stage['status']=='PASSED' and stage['exit_code']==0 and not stage['timed_out']
      and stage['error_class'] is None and workflow['controls']==workflow['gate']=='success',
      'Actual terminal Word40 acceptance is required')
    check(packet/'prerequisite/imported-audit.log',stage['log_sha256'])

def stage_target(c,packet,work,out):
    stem=MODULE.replace('.','/')
    for src,dst in [(packet/c['target']['source_path'],work/(stem+'.lean')),
                    (packet/c['target']['source_path'],out/'sources'/(stem+'.lean.txt')),
                    (packet/c['audit']['executed_source_path'],work/'ImportedAudit.lean'),
                    (packet/c['audit']['executed_source_path'],out/'ImportedAudit.lean.txt')]:
        dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(src,dst)
    require(not (work/(stem+'.olean')).exists(),'No target object may precede its compilation')

class Gate(OriginalGate):
    def verify(self):
        super().verify()
        check(self.work/'ImportedAudit.lean',AUDIT_SHA)
        check(self.out/'ImportedAudit.lean.txt',AUDIT_SHA)
    def run_loaded11(self):
        require(self.native_count==0 and not self.stages and set(self.objects)==set(MODULES)
            and set(self.sources)==set(MODULES+[MODULE]),'Exact initial source/object scope differs')
        original=dict(self.objects);self.verify()
        save(self.out/'before-bindings.json',{'sources':self.sources,'objects':self.objects,'audit_sha256':AUDIT_SHA})
        stem=MODULE.replace('.','/')
        def deadline(signum,frame):raise RuntimeError('LOADED11_NATIVE_PHASE_DEADLINE')
        previous=signal.signal(signal.SIGALRM,deadline);signal.setitimer(signal.ITIMER_REAL,120)
        try:
            self.stage('01-compile',[str(self.lean),*FLAGS,'-o',stem+'.olean',stem+'.lean'],'compile',MODULE)
            self.stage('02-replay',[str(self.checker),'--verbose',MODULE],'replay',MODULE)
            raw=self.stage('03-imported-audit',[str(self.lean),*FLAGS,'ImportedAudit.lean'],'audit',MODULE)
        finally:
            signal.setitimer(signal.ITIMER_REAL,0);signal.signal(signal.SIGALRM,previous)
            self.verify()
            require(all(self.objects.get(m)==h for m,h in original.items()),'An original import object changed')
            save(self.out/'after-bindings.json',{'sources':self.sources,'objects':self.objects,'audit_sha256':AUDIT_SHA})
        require(self.native_count==3 and len(self.stages)==3,'Exactly three native stages required')
        require({str(p.relative_to(self.work)) for p in self.work.rglob('*.olean')}==
                {m.replace('.','/')+'.olean' for m in MODULES+[MODULE]},'Exact final object set differs')
        observed={}
        for hit in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms",raw,re.S):
            name=hit.group(1) or hit.group(3)
            require(name not in observed,'Duplicate axiom report')
            observed[name]=[x.strip() for x in (hit.group(2) or '').split(',') if x.strip()]
        good=set(observed)==set(self.c['endpoints']) and all(set(v)<=ALLOWED for v in observed.values())
        save(self.out/'axiom-audit.json',{'status':'PASSED' if good else 'FAILED',
          'expected':self.c['endpoints'],'observed':observed,'allowed':sorted(ALLOWED),'objects':self.objects})
        require(good,'Complete intended eleven-endpoint axiom audit failed')
        self.verify()
        save(self.out/'loaded11-acceptance.json',{'status':'COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS_ACCEPTED',
          'module':MODULE,'source_sha256':self.sources[MODULE],'object_sha256':self.objects[MODULE],
          'dependency_source_hashes':{m:self.sources[m] for m in MODULES},'dependency_object_hashes':original,
          'executed_audit_sha256':AUDIT_SHA,'endpoints':self.c['endpoints'],'observed_axioms':observed,
          'receipts':{r['stage']:digest(self.out/(r['stage']+'.json')) for r in self.stages}})
        return observed

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--execute',action='store_true');p.add_argument('--manifest-sha256',required=True);p.add_argument('--allocation',required=True)
    a=p.parse_args()
    if not a.execute:p.error('--execute required')
    if os.environ.get('GITHUB_ACTIONS')!='true' or os.environ.get('GITHUB_REPOSITORY')!='taco-jpg/p196-algorithm':p.error('Isolated repository Actions runner required')
    if os.environ.get('GITHUB_RUN_ATTEMPT')!='1':p.error('No automatic native rerun')
    allocation='github-actions:'+os.environ['GITHUB_RUN_ID']+':1'
    if a.allocation!=allocation:p.error('Allocation differs')
    packet=Path(__file__).resolve().parent;check(packet/'manifest.json',a.manifest_sha256)
    c=json.loads((packet/'manifest.json').read_text())
    root=Path(os.environ['RUNNER_TEMP'])/('p196-r88-loaded11-'+os.environ['GITHUB_RUN_ID'])
    root.mkdir(exist_ok=False);out=root/'evidence';out.mkdir();work=root/'work';work.mkdir()
    for name in ['manifest.json',*c['controls'],*c['input_files']]:
        dest=out/'packet-source'/relative(name);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(packet/relative(name),dest)
    save(out/'start.json',{'status':'STARTED','utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'allocation':allocation,'manifest_sha256':a.manifest_sha256})
    gate=None;deps=None;failure=None;observed=None
    try:
        validate_packet(c,packet)
        inputs=Inputs(c,Path(os.environ['GITHUB_WORKSPACE']),root/'downloads',os.environ['GITHUB_TOKEN'])
        deps=load_six(inputs,c,work,out);stage_target(c,packet,work,out)
        tools=restore(inputs,c,root,out);gate=Gate(c,packet,work,out,tools)
        gate.sources=dict(deps['sources']);gate.sources[MODULE]=SOURCE_SHA;gate.objects=dict(deps['objects'])
        observed=gate.run_loaded11()
    except BaseException as exc:failure=type(exc).__name__+': '+str(exc)
    result={'status':'PASSED_LOADED11_COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS' if failure is None else 'FAILED_OR_INCOMPLETE',
      'finished_at_utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],'allocation':allocation,
      'manifest_sha256':a.manifest_sha256,'failure':failure,'verification_owner':88,'scope':[MODULE],
      'endpoints':c['endpoints'],'native_processes_started':gate.native_count if gate else 0,
      'stages':len(gate.stages) if gate else 0,'stage_receipts':gate.stages if gate else [],
      'target_object_sha256':gate.objects.get(MODULE) if gate else None,
      'source_hashes':gate.sources if gate else {},'object_hashes':gate.objects if gate else {},
      'imported_axioms':observed,'dependency_compilations':0,'dependency_replays':0,
      'dependency_bindings':deps,'predecessor':c['predecessor'],'historical_qualification':c['historical_qualification'],
      'canonical_integration':False,'original_decimal_196_status':'UNDECIDED'}
    save(out/'result.json',result);print(json.dumps(result,indent=2),flush=True)
    return 0 if failure is None else 1
if __name__=='__main__':sys.exit(main())
