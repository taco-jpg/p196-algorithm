"""Exactly one final word40 audit with mandatory original thirteen-object reuse."""
from pathlib import Path
import argparse,json,os,re,shutil,signal,sys
from base_gate import Gate as OriginalGate, restore, save, ALLOWED
from runtime_inputs import check,digest,now,relative
from composition_inputs import Inputs
from word_dependencies import load_dependencies, MODULES as DEPENDENCIES
from word_reuse import load_word40_prior, TARGETS


class Gate(OriginalGate):
    def verify(self):
        super().verify()
        if hasattr(self,'audit_sha256'):
            check(self.work/'ImportedAudit.lean',self.audit_sha256)
            check(self.out/'ImportedAudit.lean.txt',self.audit_sha256)

    def prepare_word40(self,inputs):
        self.dependency_evidence=load_dependencies(inputs,self.c,self.work,self.out)
        self.sources.update(self.dependency_evidence['sources'])
        self.objects.update(self.dependency_evidence['objects'])
        available, endpoints = set(self.objects),[]
        for item in self.c['targets']:
            m = item['module']; source = self.packet/relative(item['source_path'])
            if m in available: raise RuntimeError('Duplicate target')
            check(source,item['sha256']); raw = source.read_text()
            if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',raw):
                raise RuntimeError('Prohibited source token')
            imports = re.findall(r'(?m)^import\s+([\w.]+)\s*$',raw)
            if imports != item['imports']: raise RuntimeError('Import inventory mismatch')
            for dep in imports:
                if dep not in available and dep != 'Init' and not dep.startswith('Init.'):
                    raise RuntimeError('Unbound project import: '+dep)
            actual = re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',raw)
            ns = re.findall(r'(?m)^namespace\s+([\w.]+)\s*$',raw)
            if len(ns) != 1: raise RuntimeError('Namespace scope mismatch')
            actual = [n if n.startswith(ns[0]+'.') else ns[0]+'.'+n for n in actual]
            if actual != item['endpoints']: raise RuntimeError('Endpoint source inventory mismatch')
            rel = Path(m.replace('.','/')+'.lean'); target = self.work/rel
            target.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(source,target)
            snap = self.out/'sources'/rel.with_suffix('.lean.txt')
            snap.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(source,snap)
            self.sources[m]=item['sha256']; available.add(m); endpoints.extend(actual)
        if endpoints != self.c['endpoints'] or len(set(endpoints))!=len(endpoints):
            raise RuntimeError('Combined endpoint inventory mismatch')
        spec=self.c['imported_audit'];original=self.packet/relative(spec['source_path'])
        check(original,spec['sha256']);raw=original.read_bytes();text=raw.decode()
        if (len(raw)!=spec['bytes'] or len(re.findall(r'(?m)^example\b',text))!=40
            or re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',text)!=endpoints
            or re.findall(r'(?m)^import\s+([\w.]+)\s*$',text)!=TARGETS):
            raise RuntimeError('Supplied forty explicit imported contracts differ')
        audit=raw+b'\n'+''.join('#check @'+n+'\n' for n in endpoints).encode()
        for filename,want in self.c['frozen_audit_files'].items():
            check(self.packet/relative(filename),want)
            shutil.copyfile(self.packet/relative(filename),self.out/relative(filename))
        check(self.packet/'WordImportedTypeAudit.lean.txt',
              '8e8793f1919810476d9db0489ff226451bdc45f0e50123f8b77f24c9c2fe931d')
        shutil.copyfile(self.packet/'WordImportedTypeAudit.lean.txt',self.out/'WordImportedTypeAudit.original.lean.txt')
        if audit!=(self.packet/relative(spec['executed_source_path'])).read_bytes():
            raise RuntimeError('Generated audit differs from exact frozen execution bytes')
        inventory=json.loads((self.packet/'WordImportedTypeAudit.explicit.contracts.json').read_text())
        entries=inventory['entries']
        if (len(entries)!=40 or [e['endpoint'] for e in entries]!=endpoints
            or not all(e['original_vs_producer_equal_ignoring_whitespace']
                       and e['reconstructed_vs_original_equal_ignoring_whitespace']
                       and e['every_curried_argument_explicit'] and e['same_fully_qualified_theorem']
                       for e in entries)):
            raise RuntimeError('Complete original forty-contract inventory is required')
        (self.work/'ImportedAudit.lean').write_bytes(audit)
        (self.out/'ImportedAudit.lean.txt').write_bytes(audit)
        self.audit_sha256=spec['executed_sha256']
        save(self.out/'audit-contract-binding.json',{'status':'EXACT_CONTRACTS_STAGED_NOT_YET_EXECUTED',
            'original_source_sha256':spec['sha256'],'executed_source_sha256':self.audit_sha256,
            'explicit_examples':40,'axiom_endpoints':endpoints,'printed_type_endpoints':endpoints,
            'derivation':'Original bytes followed by one newline and forty fully qualified #check commands'})
        self.verify()
        print(json.dumps({'status':self.dependency_evidence['status'],
              'loaded_project_dependencies':list(self.objects),'new_native_processes_started':self.native_count}),flush=True)

    def restore_word40_accepted(self,inputs):
        spec=self.c.get('reuse_word40')
        if spec is None:return
        provider=self.c['archives'][spec['archive']]
        if (provider['kind']!='artifact' or provider['artifact_id']!=spec['artifact_id']
            or provider['run_id']!=spec['run_id'] or provider['source_commit']!=spec['carrier_commit']
            or provider['sha256']!=spec['artifact_sha256'] or provider['format']!='zip'):
            raise RuntimeError('Word40 prefix provider differs from its original acceptance')
        report=load_word40_prior(inputs.archive(spec['archive']),spec,self.c,
                                 self.dependency_evidence,self.work,self.out)
        for item in report['modules']:
            self.objects[item['module']]=item['object_sha256']
            self.reused[item['module']]=item
        self.verify()
        save(self.out/'word40-prior-provider.json',{'provider':provider,'records':inputs.records})
        print(json.dumps({'status':report['status'],'prior_run_id':spec['run_id'],
              'reused_targets':list(self.reused),'new_native_processes_started':self.native_count}),flush=True)


    def audit_only(self):
        """Run exactly one final imported audit with mandatory complete reuse."""
        wanted=set(TARGETS+DEPENDENCIES)
        if (self.native_count!=0 or self.stages or set(self.sources)!=wanted
            or set(self.objects)!=wanted or set(self.reused)!=set(TARGETS)):
            raise RuntimeError('All thirteen original pairs and all four reused producers are mandatory')
        expected={x['module']:x['object_sha256'] for x in self.c['expected_dependency_bindings']}
        expected.update(self.c['reuse_word40']['object_hashes'])
        if self.objects!=expected:raise RuntimeError('Original thirteen-object identity differs')
        self.verify()
        check(self.lean,self.c['runtime']['lean_sha256'])
        check(self.checker,self.c['runtime']['checker_sha256'])
        save(self.out/'audit-only-before-bindings.json',{
            'source_hashes':dict(self.sources),'object_hashes':dict(self.objects),
            'audit_sha256':self.audit_sha256,'native_processes_started':0})
        flags=['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
        def deadline(signum,frame):raise RuntimeError('AUDIT_ONLY_NATIVE_PHASE_DEADLINE')
        previous=signal.signal(signal.SIGALRM,deadline)
        signal.setitimer(signal.ITIMER_REAL,45)
        try:
            raw=self.stage('imported-audit',[str(self.lean),*flags,'ImportedAudit.lean'],'audit')
        finally:
            signal.setitimer(signal.ITIMER_REAL,0)
            signal.signal(signal.SIGALRM,previous)
        if self.native_count!=1 or len(self.stages)!=1:raise RuntimeError('Audit-only native count differs from one')
        observed={}
        for match in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]|'([^']+)' does not depend on any axioms",raw,re.S):
            name=match.group(1) or match.group(3)
            if name in observed:raise RuntimeError('Duplicate imported axiom endpoint')
            observed[name]=[x.strip() for x in (match.group(2) or '').split(',') if x.strip()]
        good=set(observed)==set(self.c['endpoints']) and all(set(v)<=ALLOWED for v in observed.values())
        save(self.out/'axiom-audit.json',{'status':'PASSED' if good else 'FAILED',
             'expected':self.c['endpoints'],'observed':observed,'allowed':sorted(ALLOWED),'objects':self.objects})
        if not good:raise RuntimeError('Exact forty-endpoint axiom audit failed')
        self.verify()
        check(self.lean,self.c['runtime']['lean_sha256'])
        check(self.checker,self.c['runtime']['checker_sha256'])
        if self.objects!=expected:raise RuntimeError('Original object binding changed')
        if {str(p.relative_to(self.work)) for p in self.work.rglob('*.olean')}!={m.replace('.','/')+'.olean' for m in wanted}:
            raise RuntimeError('Audit changed the exact thirteen-object set')
        save(self.out/'audit-only-after-bindings.json',{
            'source_hashes':dict(self.sources),'object_hashes':dict(self.objects),
            'audit_sha256':self.audit_sha256,'native_processes_started':self.native_count})
        return observed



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
    if (config['schema']!='p196-r75-word40-gate-v1' or config['ready'] is not True
        or [t['module'] for t in config['targets']]!=TARGETS
        or config['project_dependencies']!=DEPENDENCIES):
        parser.error('Word40 gate is not frozen with the reviewed scope and accepted dependencies')
    p=config['policy']
    if not (p['stage_wall_seconds']==30 and p['memory_bytes']==2*1024**3 and p['threads']==1):
        parser.error('Resource policy mismatch')
    if set(p['allowed_axioms'])!=ALLOWED:parser.error('Axiom policy mismatch')
    root=Path(os.environ['RUNNER_TEMP'])/('p196-r75-word40-'+os.environ['GITHUB_RUN_ID'])
    root.mkdir(exist_ok=False);out=root/'evidence';out.mkdir();work=root/'work';work.mkdir()
    for name in ['manifest.json',*config['controls']]:shutil.copyfile(packet/name,out/name)
    save(out/'start.json',{'status':'STARTED','utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],
        'run_id':os.environ['GITHUB_RUN_ID'],'allocation':allocation,'manifest_sha256':args.manifest_sha256})
    gate=None;failure=None;observed=None
    try:
        inputs=Inputs(config,Path(os.environ['GITHUB_WORKSPACE']),root/'downloads',os.environ['GITHUB_TOKEN'])
        tools=restore(inputs,config,root,out)
        gate=Gate(config,packet,work,out,tools);gate.prepare_word40(inputs);gate.restore_word40_accepted(inputs);observed=gate.audit_only()
    except BaseException as exc:
        failure=str(exc) if isinstance(exc,RuntimeError) else type(exc).__name__
    result={'status':'PASSED_FINAL40_EXPECTED_CONTRACTS_AND_AXIOMS' if failure is None else 'FAILED_OR_INCOMPLETE',
        'finished_at_utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],'allocation':allocation,
        'manifest_sha256':args.manifest_sha256,'failure':failure,'native_processes_started':gate.native_count if gate else 0,
        'target_objects':{m:h for m,h in gate.objects.items() if m in TARGETS} if gate else {},
        'dependency_objects':{m:h for m,h in gate.objects.items() if m in DEPENDENCIES} if gate else {},
        'accepted_targets':gate.accepted if gate else {},'reused_targets':gate.reused if gate else {},
        'imported_axioms':observed,
        'stages':len(gate.stages) if gate else 0,'scope':TARGETS,
        'canonical_integration':False,'dependency_compilations':0,'dependency_replays':0,'producer_compilations':0,'producer_replays':0,'verification_owner':88,'original_verification_owner':75,'claim_fence':2,'audit_scope':config['endpoints'],'original_decimal_196_status':'UNDECIDED'}
    save(out/'result.json',result);print(json.dumps(result,indent=2),flush=True)
    return 0 if failure is None else 1


if __name__=='__main__':sys.exit(main())
