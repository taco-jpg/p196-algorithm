"""HELD WordDFS7 hosted controller: exactly three new stages after root releases the final parent."""
from pathlib import Path
import argparse,json,os,shutil,signal,sys
from base_gate import Gate as OriginalGate,restore,save,ALLOWED
from runtime_inputs import check,digest,now,relative
from composition_inputs import Inputs
from word40_final_inputs import install_final,need,MODULES
from dfs16_inputs import install_dfs16,MODULE as DFS
from held_contracts import inspect_packet,TARGET,FLAGS
from word_reuse import axioms
class Gate(OriginalGate):
    def verify(self):
        super().verify()
        check(self.work/'ImportedAudit.lean',self.c['imported_audit']['sha256'])
    def run_target(self):
        need(set(self.objects)==set(MODULES+[DFS]) and self.native_count==0 and not self.stages,'Fourteen original dependencies required before target')
        before=dict(self.objects);self.verify()
        need({str(p.relative_to(self.work)) for p in self.work.rglob('*.olean')}=={m.replace('.','/')+'.olean' for m in before},'Unexpected input object')
        save(self.out/'before-bindings.json',{'sources':self.sources,'objects':before,'audit_sha256':self.c['imported_audit']['sha256'],'native_processes_started':0})
        rel=TARGET.replace('.','/')
        self.stage('01-compile',[str(self.lean),*FLAGS,'-o',rel+'.olean',rel+'.lean'],'compile',TARGET)
        self.stage('02-replay',[str(self.checker),'--verbose',TARGET],'replay',TARGET)
        raw=self.stage('03-imported-audit',[str(self.lean),*FLAGS,'ImportedAudit.lean'],'audit',TARGET)
        observed=axioms(raw)
        need(set(observed)==set(self.c['endpoints']) and all(set(v)<=ALLOWED for v in observed.values()),'Seven exact imported axiom reports required')
        need(self.native_count==len(self.stages)==3,'Exactly three new stages required')
        need(all(self.objects[m]==v for m,v in before.items()),'An accepted dependency object changed')
        need(set(self.objects)==set(before)|{TARGET},'Unexpected output module')
        need({str(p.relative_to(self.work)) for p in self.work.rglob('*.olean')}=={m.replace('.','/')+'.olean' for m in self.objects},'Unexpected generated object')
        self.verify()
        save(self.out/'after-bindings.json',{'sources':self.sources,'objects':self.objects,'audit_sha256':self.c['imported_audit']['sha256'],'native_processes_started':3})
        return observed
def main():
    ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--execute',action='store_true')
    ap.add_argument('--manifest-sha256',required=True);ap.add_argument('--allocation',required=True);args=ap.parse_args()
    packet=Path(__file__).resolve().parent;check(packet/'manifest.json',args.manifest_sha256)
    c=json.loads((packet/'manifest.json').read_text());report=inspect_packet(packet,c)
    # This guard precedes every archive fetch, runtime restoration and native stage.
    need(not report['execution_blockers'],'HELD: '+'; '.join(report['execution_blockers']))
    need(args.execute,'Explicit execute flag required')
    need(os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REPOSITORY')=='taco-jpg/p196-algorithm','Existing isolated repository route only')
    need(os.environ.get('GITHUB_REF')=='refs/heads/research/serotine75-k1-pairsum-verify-20261224','SAME75 branch only')
    need(os.environ.get('GITHUB_RUN_ATTEMPT')=='1','No automatic rerun')
    allocation='github-actions:'+os.environ['GITHUB_RUN_ID']+':1';need(args.allocation==allocation,'Actual allocation mismatch')
    root=Path(os.environ['RUNNER_TEMP'])/('p196-r75-worddfs7-'+os.environ['GITHUB_RUN_ID']);root.mkdir(exist_ok=False)
    out=root/'evidence';out.mkdir();work=root/'work';work.mkdir()
    for name in ['manifest.json',*c['controls'],*c['frozen_inputs']]:
        dst=out/relative(name);dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(packet/relative(name),dst)
    save(out/'start.json',{'status':'STARTED','utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'allocation':allocation,'manifest_sha256':args.manifest_sha256,'expected_parent':c['parent_commit']})
    gate=None;failure=None;observed=None;before=None
    try:
        inputs=Inputs(c,Path(os.environ['GITHUB_WORKSPACE']),root/'downloads',os.environ['GITHUB_TOKEN'])
        prior=install_final(inputs,c,work,out);dfs=install_dfs16(inputs,c,prior,work,out)
        tools=restore(inputs,c,root,out)
        target=c['targets'][0];rel=TARGET.replace('.','/')+'.lean';dst=work/rel
        dst.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(packet/target['source_path'],dst)
        snap=out/'sources'/(rel+'.txt');snap.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(dst,snap)
        shutil.copyfile(packet/c['imported_audit']['source_path'],work/'ImportedAudit.lean')
        gate=Gate(c,packet,work,out,tools)
        gate.sources={**prior['sources'],DFS:dfs['source_sha256'],TARGET:target['sha256']}
        gate.objects={**prior['objects'],DFS:dfs['object_sha256']};before=dict(gate.objects)
        check(gate.lean,c['runtime']['lean_sha256']);check(gate.checker,c['runtime']['checker_sha256'])
        def deadline(signum,frame):raise RuntimeError('WORDDFS7_WHOLE_NATIVE_PHASE_DEADLINE')
        old=signal.signal(signal.SIGALRM,deadline);signal.setitimer(signal.ITIMER_REAL,c['whole_wall_seconds'])
        try:observed=gate.run_target()
        finally:signal.setitimer(signal.ITIMER_REAL,0);signal.signal(signal.SIGALRM,old)
    except BaseException as exc:failure=str(exc) if isinstance(exc,RuntimeError) else type(exc).__name__
    if gate:
        try:
            gate.verify()
            need(before is not None and all(gate.objects.get(m)==v for m,v in before.items()),'Final dependency integrity failed')
            check(gate.lean,c['runtime']['lean_sha256']);check(gate.checker,c['runtime']['checker_sha256'])
        except BaseException as exc:failure=(failure+'; ' if failure else '')+'Final integrity: '+type(exc).__name__
    good=failure is None and gate is not None and gate.native_count==3 and observed is not None
    if good:
        acceptance={'status':'FULLY_ACCEPTED_MODULE','module':TARGET,'source_sha256':gate.sources[TARGET],'object_sha256':gate.objects[TARGET],'endpoints':c['endpoints'],'observed_axioms':observed,'allowed_axioms':sorted(ALLOWED),'audit_source_sha256':c['imported_audit']['sha256'],'audit_log_sha256':digest(out/'logs/03-imported-audit.log'),'dependency_object_bindings':gate.objects,'receipts':{k:{'path':n+'.json','sha256':digest(out/(n+'.json'))} for k,n in [('compile','01-compile'),('replay','02-replay'),('imported-audit','03-imported-audit')]}}
        save(out/'module-acceptance.json',acceptance)
    result={'status':'PASSED_WORDDFS7_THREE_STAGES_AND_SEVEN_FULL_CONTRACTS' if good else 'FAILED_OR_INCOMPLETE','failure':failure,'carrier_commit':os.environ['GITHUB_SHA'],'allocation':allocation,'manifest_sha256':args.manifest_sha256,'native_processes_started':gate.native_count if gate else 0,'stages':gate.stages if gate else [],'sources':gate.sources if gate else {},'objects':gate.objects if gate else {},'imported_axioms':observed,'dependency_compilations':0,'dependency_replays':0,'target_scope':[TARGET],'canonical_integration':False,'original_decimal196_status':'UNDECIDED'}
    save(out/'result.json',result);print(json.dumps(result,indent=2));return 0 if good else 1
if __name__=='__main__':sys.exit(main())
