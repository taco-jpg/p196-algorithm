"""Pinned core-only hosted gate. No native process runs on import."""
from pathlib import Path
import argparse, hashlib, json, os, re, resource, shutil, signal, subprocess, sys, tarfile, time
from runtime_inputs import Inputs, check, digest, now, relative
from prior_reuse import load_prior

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def save(path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = path.with_name(path.name + '.tmp')
    temp.write_text(json.dumps(obj, indent=2, sort_keys=True) + '\n')
    os.replace(temp, path)


def wanted(path, spec):
    return (path in [spec['lean_path'], spec['checker_path']] or
            (path.startswith('runtime/toolchain/lib/') and
             (path.endswith('.olean') or '.so' in Path(path).name)))


def restore(inputs, config, root, out):
    spec = config['runtime']
    mp = inputs.member('runtime', 'runtime_manifest.json', root/'runtime_manifest.json',
                       spec['manifest_sha256'], 8*1024**2)
    manifest = json.loads(mp.read_text())
    if (manifest['checker_commit'] != spec['checker_commit'] or
        manifest['p196_compilations'] != 0 or manifest['p196_replays'] != 0):
        raise RuntimeError('Runtime provenance mismatch')
    tp = inputs.member('runtime', 'runtime.tar.gz', root/'runtime.tar.gz',
                       spec['tar_sha256'], 700*1024**2)
    records = {r['path']: r for r in manifest['files']}
    if len(records) != len(manifest['files']): raise RuntimeError('Duplicate runtime record')
    dest = root/'tools'; dest.mkdir()
    seen, selected = set(), []
    with tarfile.open(tp, 'r:gz') as archive:
        for entry in archive:
            name = str(relative(entry.name))
            if name in seen: raise RuntimeError('Duplicate runtime member')
            seen.add(name)
            if not wanted(name, spec): continue
            r = records[name]; target = dest/relative(name)
            target.parent.mkdir(parents=True, exist_ok=True)
            if entry.isfile() and r['type'] == 'file':
                if entry.size != r['bytes']: raise RuntimeError('Runtime size mismatch')
                with archive.extractfile(entry) as src, target.open('xb') as dst:
                    shutil.copyfileobj(src, dst, 1<<20)
                target.chmod(entry.mode & 0o777); check(target, r['sha256'])
            elif entry.issym() and r['type'] == 'symlink':
                if entry.linkname != r['target']: raise RuntimeError('Runtime symlink mismatch')
                target.symlink_to(entry.linkname)
                target.resolve().relative_to(dest)
            else: raise RuntimeError('Unexpected selected runtime type')
            selected.append(r)
    expected = {n for n,r in records.items() if wanted(n,spec) and r['type'] != 'directory'}
    if expected != {r['path'] for r in selected}: raise RuntimeError('Missing selected runtime member')
    for r in selected:
        if r['type'] == 'symlink' and not (dest/r['path']).exists():
            raise RuntimeError('Dangling runtime link')
    check(dest/spec['lean_path'], spec['lean_sha256'])
    check(dest/spec['checker_path'], spec['checker_sha256'])
    save(out/'runtime-bindings.json', {'checker_commit': spec['checker_commit'],
         'manifest_sha256': spec['manifest_sha256'], 'selected': selected, 'providers': inputs.records})
    shutil.copyfile(mp, out/'runtime_manifest.json')
    return dest


class Gate:
    def __init__(self, config, packet, work, out, tools):
        self.c,self.packet,self.work,self.out = config,packet,work,out
        self.lean = tools/config['runtime']['lean_path']
        self.checker = tools/config['runtime']['checker_path']
        sysroot = self.lean.parent.parent
        self.env = {'PATH': str(self.lean.parent)+os.pathsep+os.defpath,
            'LEAN_PATH': str(work), 'LEAN_SYSROOT': str(sysroot),
            'LD_LIBRARY_PATH': str(sysroot/'lib/lean')+os.pathsep+str(sysroot/'lib'),
            'LEAN_NUM_THREADS':'1', 'KERNEL_REPLAY_JOBS':'1', 'LC_ALL':'C'}
        self.sources,self.objects,self.stages = {},{},[]
        self.native_count = 0
        self.accepted = {}
        self.reused = {}

    def prepare(self):
        available, endpoints = set(),[]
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
        audit=''.join('import '+i['module']+'\n' for i in self.c['targets'])
        audit+='\nset_option autoImplicit false\nset_option Elab.async false\n'
        audit+=''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in endpoints)
        (self.work/'ImportedAudit.lean').write_text(audit)
        (self.out/'ImportedAudit.lean.txt').write_text(audit)

    def restore_accepted(self,inputs):
        spec=self.c.get('reuse')
        if spec is None:return
        provider=self.c['archives'][spec['archive']]
        if (provider['kind']!='artifact' or provider['artifact_id']!=spec['artifact_id']
            or provider['run_id']!=spec['run_id'] or provider['source_commit']!=spec['carrier_commit']
            or provider['sha256']!=spec['artifact_sha256'] or provider['format']!='zip'):
            raise RuntimeError('Prior artifact provider differs from pinned acceptance origin')
        archive=inputs.archive(spec['archive'])
        report=load_prior(archive,spec,self.c,self.work,self.out)
        save(self.out/'prior-provider.json',{'provider':provider,'records':inputs.records})
        for item in report['modules']:
            module=item['module']
            self.objects[module]=item['object_sha256']
            self.reused[module]=item
        self.verify()
        print(json.dumps({'status':report['status'],'prior_run_id':spec['run_id'],
              'reused_objects':{m:self.objects[m] for m in self.reused},
              'original_native_stages_preserved':3*len(self.reused),
              'new_native_processes_started':self.native_count}),flush=True)

    def verify(self):
        for m,h in self.sources.items(): check(self.work/(m.replace('.','/')+'.lean'),h)
        for m,h in self.objects.items(): check(self.work/(m.replace('.','/')+'.olean'),h)

    def stage(self,name,command,kind,module=None):
        self.verify(); p=self.c['policy']; cpu=min(os.sched_getaffinity(0))
        def limits():
            resource.setrlimit(resource.RLIMIT_AS,(p['memory_bytes'],p['memory_bytes']))
            resource.setrlimit(resource.RLIMIT_STACK,(64<<20,64<<20))
            resource.setrlimit(resource.RLIMIT_CORE,(0,0)); os.sched_setaffinity(0,{cpu})
        log=self.out/'logs'/(name+'.log'); log.parent.mkdir(exist_ok=True)
        r={'stage':name,'kind':kind,'module':module,'command':command,'cwd':str(self.work),
           'started_at_utc':now(),'source_hashes':dict(self.sources),'prior_objects':dict(self.objects),
           'policy':p,'cpu_affinity':[cpu],'status':'STARTED'}
        save(self.out/(name+'.json'),r)
        start=time.monotonic(); proc=None; rc=None; error=None; timeout=False
        try:
            with log.open('xb') as output:
                proc=subprocess.Popen(command,cwd=self.work,env=self.env,stdout=output,
                    stderr=subprocess.STDOUT,preexec_fn=limits,start_new_session=True)
                self.native_count+=1
                try: rc=proc.wait(timeout=p['stage_wall_seconds'])
                except subprocess.TimeoutExpired:
                    timeout=True; os.killpg(proc.pid,signal.SIGKILL); rc=proc.wait(timeout=10)
        except BaseException as exc:
            error=type(exc).__name__
            if proc is not None and proc.poll() is None:
                os.killpg(proc.pid,signal.SIGKILL)
                try: rc=proc.wait(timeout=10)
                except subprocess.TimeoutExpired: error='UnreapedProcess'
        r.update({'finished_at_utc':now(),'seconds':time.monotonic()-start,'exit_code':rc,
                  'timed_out':timeout,'error_class':error,'log_sha256':digest(log) if log.exists() else None})
        try:
            self.verify()
            if kind=='compile':
                obj=self.work/(module.replace('.','/')+'.olean')
                if obj.exists():
                    r['produced_object_sha256']=digest(obj)
                    dst=self.out/'objects'/obj.relative_to(self.work)
                    dst.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(obj,dst)
                if rc==0:
                    if not obj.is_file(): raise RuntimeError('Zero exit without object')
                    self.objects[module]=digest(obj)
        except Exception as exc: r['integrity_error']=type(exc).__name__
        raw=log.read_text(errors='replace') if log.exists() else ''
        good=rc==0 and not timeout and error is None and 'integrity_error' not in r and not re.search(r'\bwarning:',raw)
        r['status']='PASSED' if good else 'FAILED_OR_INCOMPLETE'
        save(self.out/(name+'.json'),r); self.stages.append(r)
        print(json.dumps({'stage':name,'status':r['status'],'exit_code':rc}),flush=True)
        print(raw,flush=True)
        if not good: raise RuntimeError('Actual native stage failed: '+name)
        return raw

    def module_audit(self,index,item,flags):
        module=item['module']; endpoints=item['endpoints']
        name=f'{index:02d}-imported-audit'
        filename=f'ImportedAudit{index:02d}.lean'
        source='import '+module+'\n\nset_option autoImplicit false\nset_option Elab.async false\n'
        source+=''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in endpoints)
        (self.work/filename).write_text(source)
        (self.out/(filename+'.txt')).write_text(source)
        raw=self.stage(name,[str(self.lean),*flags,filename],'audit',module)
        observed={}
        matches=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw,re.S))
        matches+=list(re.finditer(r"'([^']+)' does not depend on any axioms",raw))
        for match in matches:
            endpoint=match.group(1)
            if endpoint in observed:raise RuntimeError('Duplicate module audit endpoint')
            observed[endpoint]=[x.strip() for x in match.group(2).split(',') if x.strip()] if match.lastindex==2 else []
        good=set(observed)==set(endpoints) and all(set(v)<=ALLOWED for v in observed.values())
        receipts={kind:f'{index:02d}-{kind}.json' for kind in ['compile','replay','imported-audit']}
        record={'status':'FULLY_ACCEPTED_MODULE' if good else 'FAILED_IMPORTED_ENDPOINT_AUDIT',
                'module':module,'source_sha256':self.sources[module],'object_sha256':self.objects[module],
                'endpoints':endpoints,'observed_axioms':observed,'allowed_axioms':sorted(ALLOWED),
                'receipts':{kind:{'path':path,'sha256':digest(self.out/path)} for kind,path in receipts.items()},
                'audit_source_sha256':digest(self.work/filename),
                'audit_log_sha256':digest(self.out/'logs'/(name+'.log')),
                'dependency_object_bindings':dict(self.objects)}
        if good:self.verify()
        save(self.out/f'{index:02d}-module-acceptance.json',record)
        if not good:raise RuntimeError('Exact module imported endpoint audit failed: '+module)
        self.accepted[module]=record

    def run(self):
        flags=['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
        for index,item in enumerate(self.c['targets'],1):
            m=item['module']; rel=m.replace('.','/')
            if m in self.reused:
                self.verify()
                print(json.dumps({'module':m,'status':'REUSED_ORIGINAL_FULLY_ACCEPTED_MODULE',
                      'compile_replay_module_audit_skipped':True}),flush=True)
                continue
            self.stage(f'{index:02d}-compile',[str(self.lean),*flags,'-o',rel+'.olean',rel+'.lean'],'compile',m)
            self.stage(f'{index:02d}-replay',[str(self.checker),'--verbose',m],'replay',m)
            self.module_audit(index,item,flags)
        raw=self.stage('imported-audit',[str(self.lean),*flags,'ImportedAudit.lean'],'audit')
        observed={}
        matches=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw,re.S))
        matches+=list(re.finditer(r"'([^']+)' does not depend on any axioms",raw))
        for match in matches:
            name=match.group(1)
            if name in observed: raise RuntimeError('Duplicate imported audit endpoint')
            observed[name]=[x.strip() for x in match.group(2).split(',') if x.strip()] if match.lastindex==2 else []
        good=set(observed)==set(self.c['endpoints']) and all(set(v)<=ALLOWED for v in observed.values())
        save(self.out/'axiom-audit.json',{'status':'PASSED' if good else 'FAILED',
             'expected':self.c['endpoints'],'observed':observed,'allowed':sorted(ALLOWED),'objects':self.objects})
        if not good: raise RuntimeError('Exact imported endpoint audit failed')
        self.verify(); return observed


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--execute',action='store_true')
    parser.add_argument('--manifest-sha256',required=True)
    parser.add_argument('--allocation',required=True)
    args=parser.parse_args()
    if not args.execute: parser.error('--execute is required')
    if os.environ.get('GITHUB_ACTIONS')!='true' or os.environ.get('GITHUB_REPOSITORY')!='taco-jpg/p196-algorithm':
        parser.error('Restricted to the isolated repository Actions runner')
    if os.environ.get('GITHUB_RUN_ATTEMPT')!='1': parser.error('No automatic native rerun')
    allocation='github-actions:'+os.environ['GITHUB_RUN_ID']+':1'
    if args.allocation!=allocation: parser.error('Actual allocation identity mismatch')
    packet=Path(__file__).resolve().parent
    check(packet/'manifest.json',args.manifest_sha256)
    c=json.loads((packet/'manifest.json').read_text())
    for f,h in c['controls'].items(): check(packet/relative(f),h)
    p=c['policy']
    if c['schema']!='p196-r75-core-only-gate-v1' or c['dependencies']!=[]:
        parser.error('Scope is the initial core-only target set')
    if not (0<p['stage_wall_seconds']<=1200 and 0<p['memory_bytes']<=2*1024**3 and p['threads']==1):
        parser.error('Resource policy mismatch')
    if set(p['allowed_axioms'])!=ALLOWED: parser.error('Axiom policy mismatch')
    root=Path(os.environ['RUNNER_TEMP'])/('p196-r75-'+os.environ['GITHUB_RUN_ID'])
    root.mkdir(exist_ok=False); out=root/'evidence'; out.mkdir(); work=root/'work'; work.mkdir()
    for f in ['manifest.json',*c['controls']]: shutil.copyfile(packet/f,out/f)
    save(out/'start.json',{'status':'STARTED','utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],
         'run_id':os.environ['GITHUB_RUN_ID'],'allocation':allocation,'manifest_sha256':args.manifest_sha256})
    gate=None; failure=None; axioms=None
    try:
        inputs=Inputs(c,Path(os.environ['GITHUB_WORKSPACE']),root/'downloads',os.environ['GITHUB_TOKEN'])
        tools=restore(inputs,c,root,out)
        gate=Gate(c,packet,work,out,tools); gate.prepare(); gate.restore_accepted(inputs); axioms=gate.run()
    except Exception as exc:
        failure=str(exc) if isinstance(exc,RuntimeError) else type(exc).__name__
    result={'status':'PASSED_ALL_TARGETS_AND_IMPORTED_AXIOMS' if failure is None else 'FAILED_OR_INCOMPLETE',
            'finished_at_utc':now(),'carrier_commit':os.environ['GITHUB_SHA'],'allocation':allocation,
            'manifest_sha256':args.manifest_sha256,'failure':failure,
            'native_processes_started':gate.native_count if gate else 0,
            'target_objects':gate.objects if gate else {},'imported_axioms':axioms,
            'accepted_targets':gate.accepted if gate else {},
            'reused_targets':gate.reused if gate else {},
            'stages':len(gate.stages) if gate else 0,'scope':[t['module'] for t in c['targets']],
            'canonical_integration':False,'dependency_rebuilds':0}
    save(out/'result.json',result); print(json.dumps(result,indent=2),flush=True)
    return 0 if failure is None else 1


if __name__=='__main__':
    sys.exit(main())
