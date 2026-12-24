"""Hosted LengthTransport4 recovery: seven accepted imports and exactly three new stages."""
from pathlib import Path
import argparse,json,os,re,shutil,signal,sys
from base_gate import Gate as OriginalGate,restore,save,ALLOWED
from runtime_inputs import Inputs,check,digest,now,relative
from length_dependencies import load_seven,MODULES
MODULE='P196.K1WindowRetention.LengthTransport'
SOURCE_SHA='eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa'
ORIGINAL_AUDIT_SHA='3630d54c2187988141bc4d2cccf7394ae20ae2f288f854d7dd384ef0f85e88a2'
AUDIT_SHA='4e395c0a63cf7376210a2451d2cce16356c7e2edf3e5b752ebd7fe6a4d21de31'
FLAGS=['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
def require(ok,message):
    if not ok:raise RuntimeError(message)
def validate_packet(c,packet):
    require(c['schema']=='p196-r88-length4-recovery-gate-v1' and c['target']['module']==MODULE
      and c['target']['sha256']==SOURCE_SHA and c['native_stage_count']==3
      and c['dependency_compilations']==c['dependency_replays']==0,'Frozen LengthTransport4 scope differs')
    p=c['policy']
    require(p['stage_wall_seconds']==30 and p['memory_bytes']==2147483648 and p['threads']==1
      and set(p['allowed_axioms'])==ALLOWED and c['whole_native_wall_seconds']==120
      and c['native_flags']==FLAGS,'Resource or axiom policy differs')
    for name,want in c['controls'].items():check(packet/relative(name),want)
    for name,want in c['input_files'].items():check(packet/relative(name),want)
    source=(packet/c['target']['source_path']).read_text()
    require(not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',source),'Prohibited producer token')
    require(re.findall(r'(?m)^import\s+([\w.]+)\s*$',source)==c['target']['imports'],'Target imports differ')
    ends=c['endpoints'];printed=re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',source)
    printed=[n if n.startswith(MODULE+'.') else MODULE+'.'+n for n in printed]
    require(len(ends)==len(set(ends))==4 and printed==ends,'Four exact endpoints required')
    original=packet/c['audit']['source_path'];executed=packet/c['audit']['executed_source_path']
    check(original,ORIGINAL_AUDIT_SHA);check(executed,AUDIT_SHA);text=original.read_text()
    require(len(re.findall(r'(?m)^example\b',text))==4
      and re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',text)==ends
      and executed.read_bytes()==original.read_bytes()+('\n'+''.join('#check @'+n+'\n' for n in ends)).encode(),
      'Complete intended audit differs')
    require(c['verification_owner']==88 and c['verification_fence']==2
      and c['owner_assignment_event']==5045 and c['source_owner']==88
      and c['publication_parent']=='b7a57fd8ffb58cf1934c60f3f17b266e6a46d6dc',
      'Recovery ownership, fence or publication parent differs')
    held=c['held77_provenance']
    require(held['commit']=='384e6d364584e058232d989fc21d41636560ba70'
      and held['controller_sha256']=='716cbf97fea556bd13d60dec97fff6d7131b400a11b34fe4ca21e930f89b823e'
      and held['manifest_sha256']=='5f01fa0f80b6cf7c42a4dc2f298022b0ca7c3b48107334f217188538bd56e71b',
      'Historical held77 controls changed')
    check(packet/'provenance/held77/controller.py',held['controller_sha256'])
    check(packet/'provenance/held77/manifest.json',held['manifest_sha256'])
    contracts=json.loads((packet/'contracts.json').read_text())
    require(contracts['module']==MODULE and contracts['endpoint_count']==4
      and [x['endpoint'] for x in contracts['entries']]==ends
      and all(x['all_outer_parameters_explicitly_applied'] and x['producer_audit_binding_equal_modulo_whitespace']
              for x in contracts['entries'])
      and sum(len(x['parameter_order']) for x in contracts['entries'])==23,
      'Original four complete contracts and explicit binders differ')
    previous=c['predecessor']
    require(previous['run_id']==51680732175 and previous['artifact_id']==17806153052
      and previous['source_commit']=='487a661c3d2cf2c0848ed63fdf033e71049622f2'
      and previous['accepted_serotine_event']==4806,'Wrong accepted Loaded11 predecessor')
    root_review=json.loads((packet/'prerequisite/loaded11/PARENT_REVIEW.json').read_text())
    independent=json.loads((packet/'prerequisite/loaded11/INDEPENDENT_ACTUAL_REVIEW.json').read_text())
    require(root_review['status']=='PASS_ROOT_ACTUAL_ARTIFACT_REVIEW'
      and independent['status']=='PASS_ACTUAL_LOADED11_RETRY_ACCEPTANCE'
      and root_review['check_count']==155 and independent['checks_passed']==280
      and all(r['run_id']==previous['run_id'] and r['artifact_id']==previous['artifact_id']
              and r['source_commit']==previous['source_commit'] for r in [root_review,independent]),
      'Genuine root and independent Loaded11 acceptance reviews are required')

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
        check(self.lean,self.c['runtime']['lean_sha256'])
        check(self.checker,self.c['runtime']['checker_sha256'])
        check(self.work/'ImportedAudit.lean',AUDIT_SHA)
        check(self.out/'ImportedAudit.lean.txt',AUDIT_SHA)
    def run_length4(self):
        require(self.native_count==0 and not self.stages and set(self.objects)==set(MODULES)
            and set(self.sources)==set(MODULES+[MODULE]),'Exact initial source/object scope differs')
        original=dict(self.objects);self.verify()
        save(self.out/'before-bindings.json',{'sources':self.sources,'objects':self.objects,'audit_sha256':AUDIT_SHA})
        stem=MODULE.replace('.','/')
        def deadline(signum,frame):raise RuntimeError('LENGTH4_NATIVE_PHASE_DEADLINE')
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
        require(good,'Complete intended four-endpoint axiom audit failed')
        display_names=re.findall(r'(?m)^@?([A-Za-z_][A-Za-z0-9_.]*)[ \t]*(?=[:({])',raw)
        printed=[name if name.startswith(MODULE+'.') else MODULE+'.'+name for name in display_names]
        require(printed==self.c['endpoints'],'Four complete imported type displays are required')
        self.verify()
        save(self.out/'length4-acceptance.json',{'status':'COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS_ACCEPTED',
          'module':MODULE,'source_sha256':self.sources[MODULE],'object_sha256':self.objects[MODULE],
          'dependency_source_hashes':{m:self.sources[m] for m in MODULES},'dependency_object_hashes':original,
          'executed_audit_sha256':AUDIT_SHA,'endpoints':self.c['endpoints'],'observed_axioms':observed,
          'full_expected_type_examples':4,'printed_full_types':len(printed),
          'verification_owner':88,'verification_fence':2,'owner_assignment_event':5045,
          'receipts':{r['stage']:digest(self.out/(r['stage']+'.json')) for r in self.stages}})
        return observed

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--execute',action='store_true');p.add_argument('--manifest-sha256',required=True);p.add_argument('--allocation',required=True)
    a=p.parse_args()
    if not a.execute:p.error('--execute required')
    if os.environ.get('GITHUB_ACTIONS')!='true' or os.environ.get('GITHUB_REPOSITORY')!='taco-jpg/p196-algorithm':p.error('Isolated repository Actions runner required')
    if os.environ.get('GITHUB_RUN_ATTEMPT')!='1':p.error('No automatic native rerun')
    if os.environ.get('GITHUB_EVENT_NAME')!='push' or os.environ.get('GITHUB_REF')!='refs/heads/research/serotine75-k1-pairsum-verify-20261224':p.error('Only the allocated existing75 push route is allowed')
    allocation='github-actions:'+os.environ['GITHUB_RUN_ID']+':1'
    if a.allocation!=allocation:p.error('Allocation differs')
    packet=Path(__file__).resolve().parent;check(packet/'manifest.json',a.manifest_sha256)
    c=json.loads((packet/'manifest.json').read_text())
    root=Path(os.environ['RUNNER_TEMP'])/('p196-r88-length4-'+os.environ['GITHUB_RUN_ID'])
    root.mkdir(exist_ok=False);out=root/'evidence';out.mkdir();work=root/'work';work.mkdir()
    for name in ['manifest.json',*c['controls'],*c['input_files']]:
        dest=out/'packet-source'/relative(name);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(packet/relative(name),dest)
    save(out/'start.json',{'status':'STARTED','utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'allocation':allocation,'manifest_sha256':a.manifest_sha256})
    gate=None;deps=None;failure=None;observed=None
    try:
        validate_packet(c,packet)
        inputs=Inputs(c,Path(os.environ['GITHUB_WORKSPACE']),root/'downloads',os.environ['GITHUB_TOKEN'])
        deps=load_seven(inputs,c,work,out);stage_target(c,packet,work,out)
        tools=restore(inputs,c,root,out);gate=Gate(c,packet,work,out,tools)
        gate.sources=dict(deps['sources']);gate.sources[MODULE]=SOURCE_SHA;gate.objects=dict(deps['objects'])
        observed=gate.run_length4()
    except BaseException as exc:failure=type(exc).__name__+': '+str(exc)
    result={'status':'PASSED_LENGTH4_COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS' if failure is None else 'FAILED_OR_INCOMPLETE',
      'finished_at_utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],'allocation':allocation,
      'manifest_sha256':a.manifest_sha256,'failure':failure,'verification_owner':88,'verification_fence':2,'owner_assignment_event':5045,'scope':[MODULE],
      'endpoints':c['endpoints'],'native_processes_started':gate.native_count if gate else 0,
      'stages':len(gate.stages) if gate else 0,'stage_receipts':gate.stages if gate else [],
      'target_object_sha256':gate.objects.get(MODULE) if gate else None,
      'source_hashes':gate.sources if gate else {},'object_hashes':gate.objects if gate else {},
      'imported_axioms':observed,'dependency_compilations':0,'dependency_replays':0,
      'dependency_bindings':deps,'predecessor':c['predecessor'],'held77_provenance':c['held77_provenance'],'historical_qualification':c['historical_qualification'],
      'canonical_integration':False,'original_decimal_196_status':'UNDECIDED'}
    save(out/'result.json',result);print(json.dumps(result,indent=2),flush=True)
    return 0 if failure is None else 1
if __name__=='__main__':sys.exit(main())
