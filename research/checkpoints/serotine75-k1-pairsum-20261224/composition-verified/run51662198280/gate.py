"""One new composition target; all six dependencies retain original acceptance."""
from pathlib import Path
import argparse,json,os,re,shutil,sys
from base_gate import Gate as ExistingGate, restore, save, ALLOWED
from runtime_inputs import check,digest,now,relative
from composition_inputs import Inputs
from dependencies import load_dependencies
from prior_reuse import FLAGS

MODULE='P196.K1MaskNormalization.PairSumComposition'


class Gate(ExistingGate):
    def prepare_composition(self,inputs):
        self.dependency_evidence=load_dependencies(inputs,self.c,self.work,self.out)
        self.sources.update(self.dependency_evidence['sources'])
        self.objects.update(self.dependency_evidence['objects'])
        item=self.c['targets'][0];m=item['module'];source=self.packet/relative(item['source_path'])
        check(source,item['sha256']);raw=source.read_text()
        if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',raw):
            raise RuntimeError('Prohibited composition source token')
        imports=re.findall(r'(?m)^import\s+([\w.]+)\s*$',raw)
        if imports!=item['imports'] or any(d not in self.objects for d in imports):
            raise RuntimeError('Composition imports are not the accepted dependencies')
        namespace=re.findall(r'(?m)^namespace\s+([\w.]+)\s*$',raw)
        if len(namespace)!=1:raise RuntimeError('Composition namespace inventory mismatch')
        endpoints=re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',raw)
        endpoints=[e if e.startswith(namespace[0]+'.') else namespace[0]+'.'+e for e in endpoints]
        if endpoints!=item['endpoints'] or endpoints!=self.c['endpoints'] or len(set(endpoints))!=3:
            raise RuntimeError('Composition exact three-endpoint inventory mismatch')
        rel=Path(m.replace('.','/')+'.lean');target=self.work/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb') as stream:stream.write(source.read_bytes())
        snapshot=self.out/'sources'/rel.with_suffix('.lean.txt')
        snapshot.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(source,snapshot)
        self.sources[m]=item['sha256'];self.verify()
        print(json.dumps({'status':self.dependency_evidence['status'],
              'dependency_objects':self.objects,'new_native_processes_started':self.native_count}),flush=True)

    def run(self):
        item=self.c['targets'][0];m=item['module'];rel=m.replace('.','/')
        self.stage('01-compile',[str(self.lean),*FLAGS,'-o',rel+'.olean',rel+'.lean'],'compile',m)
        self.stage('01-replay',[str(self.checker),'--verbose',m],'replay',m)
        self.module_audit(1,item,FLAGS)
        self.verify()
        return self.accepted[m]['observed_axioms']


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--execute',action='store_true')
    parser.add_argument('--manifest-sha256',required=True)
    parser.add_argument('--allocation',required=True)
    args=parser.parse_args()
    if not args.execute:parser.error('--execute is required')
    if os.environ.get('GITHUB_ACTIONS')!='true' or os.environ.get('GITHUB_REPOSITORY')!='taco-jpg/p196-algorithm':
        parser.error('Restricted to the isolated repository Actions runner')
    if os.environ.get('GITHUB_RUN_ATTEMPT')!='1':parser.error('No automatic native rerun')
    allocation='github-actions:'+os.environ['GITHUB_RUN_ID']+':1'
    if args.allocation!=allocation:parser.error('Actual allocation identity mismatch')
    packet=Path(__file__).resolve().parent;check(packet/'manifest.json',args.manifest_sha256)
    config=json.loads((packet/'manifest.json').read_text())
    for name,sha in config['controls'].items():check(packet/relative(name),sha)
    if (config['schema']!='p196-r75-composition-only-gate-v1' or config['ready'] is not True
        or [t['module'] for t in config['targets']]!=[MODULE]):
        parser.error('Composition gate is not frozen with successful dependency evidence')
    p=config['policy']
    if not (0<p['stage_wall_seconds']<=1200 and 0<p['memory_bytes']<=2*1024**3 and p['threads']==1):
        parser.error('Resource policy mismatch')
    if set(p['allowed_axioms'])!=ALLOWED:parser.error('Axiom policy mismatch')
    root=Path(os.environ['RUNNER_TEMP'])/('p196-r75-composition-'+os.environ['GITHUB_RUN_ID'])
    root.mkdir(exist_ok=False);out=root/'evidence';out.mkdir();work=root/'work';work.mkdir()
    for name in ['manifest.json',*config['controls']]:shutil.copyfile(packet/name,out/name)
    save(out/'start.json',{'status':'STARTED','utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],
        'run_id':os.environ['GITHUB_RUN_ID'],'allocation':allocation,'manifest_sha256':args.manifest_sha256})
    gate=None;failure=None;observed=None
    try:
        inputs=Inputs(config,Path(os.environ['GITHUB_WORKSPACE']),root/'downloads',os.environ['GITHUB_TOKEN'])
        tools=restore(inputs,config,root,out)
        gate=Gate(config,packet,work,out,tools);gate.prepare_composition(inputs);observed=gate.run()
    except Exception as exc:
        failure=str(exc) if isinstance(exc,RuntimeError) else type(exc).__name__
    result={'status':'PASSED_COMPOSITION_AND_IMPORTED_AXIOMS' if failure is None else 'FAILED_OR_INCOMPLETE',
        'finished_at_utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],'allocation':allocation,
        'manifest_sha256':args.manifest_sha256,'failure':failure,'native_processes_started':gate.native_count if gate else 0,
        'target_objects':{MODULE:gate.objects[MODULE]} if gate and MODULE in gate.objects else {},
        'dependency_objects':{m:h for m,h in gate.objects.items() if m!=MODULE} if gate else {},
        'accepted_targets':gate.accepted if gate else {},'imported_axioms':observed,
        'stages':len(gate.stages) if gate else 0,'scope':[MODULE],
        'canonical_integration':False,'dependency_compilations':0,'dependency_replays':0}
    save(out/'result.json',result);print(json.dumps(result,indent=2),flush=True)
    return 0 if failure is None else 1


if __name__=='__main__':sys.exit(main())
