"""Validate and load an exact previously accepted word40 prefix; never run native code.
The caller first downloads the pinned archive through runtime_inputs.Inputs.
Every reused word40 object retains its original compile, replay and imported audit.
This adapter explicitly binds the nine accepted dependency objects in their original evidence contexts.
"""
from pathlib import Path, PurePosixPath
import hashlib, io, json, re, shutil, stat, zipfile
from word_dependencies import MODULES as DEPENDENCIES

TARGETS=["P196.K1WindowRetention."+n for n in ["Support","WordScans","WordStep","WordHorizon"]]

ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FLAGS = ['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']


def digest_bytes(data):return hashlib.sha256(data).hexdigest()


def digest_file(path):
    h=hashlib.sha256()
    with Path(path).open('rb') as stream:
        for data in iter(lambda:stream.read(1<<20),b''):h.update(data)
    return h.hexdigest()


def axioms(raw):
    observed={}
    matches=list(re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw,re.S))
    matches+=list(re.finditer(r"'([^']+)' does not depend on any axioms",raw))
    for match in matches:
        name=match.group(1)
        if name in observed:raise RuntimeError('Duplicate imported axiom endpoint')
        observed[name]=[x.strip() for x in match.group(2).split(',') if x.strip()] if match.lastindex==2 else []
    return observed


def inspect_word40_prior(archive_path, expected, current, dependencies, _depth=0):
    """Validate only the explicitly requested, contiguous original target prefix.

    expected binds artifact_sha256/artifact_bytes, carrier_commit, run_id,
    manifest_sha256, modules and object_hashes. An overall failed run is allowed
    only because each selected module has its own genuine accepted receipt.
    """
    if _depth>8:raise RuntimeError('Prior acceptance chain exceeds finite depth limit')
    if isinstance(archive_path,bytes):
        if len(archive_path)!=expected['artifact_bytes'] or digest_bytes(archive_path)!=expected['artifact_sha256']:
            raise RuntimeError('Nested prior artifact size or hash mismatch')
        carrier=io.BytesIO(archive_path)
    else:
        archive_path=Path(archive_path)
        if archive_path.stat().st_size!=expected['artifact_bytes'] or digest_file(archive_path)!=expected['artifact_sha256']:
            raise RuntimeError('Prior artifact size or hash mismatch')
        carrier=archive_path
    with zipfile.ZipFile(carrier) as archive:
        infos=archive.infolist(); names=[x.filename for x in infos]
        if len(names)!=len(set(names)):raise RuntimeError('Duplicate prior artifact member')
        for info in infos:
            p=PurePosixPath(info.filename)
            if (p.is_absolute() or '..' in p.parts or '\\' in info.filename
                or stat.S_ISLNK(info.external_attr>>16)):
                raise RuntimeError('Unsafe prior artifact member')
        def read(name,sha=None):
            info=archive.getinfo(name)
            if info.is_dir() or info.file_size>64*1024**2:raise RuntimeError('Invalid selected prior member')
            data=archive.read(name)
            if sha is not None and digest_bytes(data)!=sha:raise RuntimeError('Prior member hash mismatch: '+name)
            return data
        def obj(name):return json.loads(read(name))
        old=json.loads(read('manifest.json',expected['manifest_sha256']))
        for path,sha in old['controls'].items():read(path,sha)
        start,result=obj('start.json'),obj('result.json')
        for record in [start,result]:
            if (record['carrier_commit']!=expected['carrier_commit']
                or record['manifest_sha256']!=expected['manifest_sha256']
                or record['allocation']!='github-actions:'+str(expected['run_id'])+':1'):
                raise RuntimeError('Prior carrier/manifest/allocation mismatch')
        if str(start['run_id'])!=str(expected['run_id']):raise RuntimeError('Prior run identity mismatch')
        if old['schema']!='p196-r75-word40-gate-v1' or current['schema']!=old['schema']:
            raise RuntimeError('Artifact is not an original word40 gate')
        for key in ['runtime','accepted_dependencies','own_dependency_targets','own_dependency_policy','expected_dependency_bindings']:
            if old[key]!=current[key]:raise RuntimeError('Original word40 dependency or runtime identity changed')
        for key in ['runtime','root7','own','nat12']:
            if old['archives'][key]!=current['archives'][key]:raise RuntimeError('Original dependency provider changed')
        if old['project_dependencies']!=DEPENDENCIES or current['project_dependencies']!=DEPENDENCIES:
            raise RuntimeError('Word40 minimal dependency scope changed')
        for policy in [old['policy'],current['policy']]:
            if (not 0<policy['memory_bytes']<=2*1024**3 or not 0<policy['stage_wall_seconds']<=1200
                or policy['threads']!=1 or set(policy['allowed_axioms'])!=ALLOWED):
                raise RuntimeError('Original or current word40 resource/axiom policy is invalid')
        if obj('dependency-bindings.json')!=dependencies:
            raise RuntimeError('Original word40 accepted dependency evidence differs')
        if set(dependencies['objects'])!=set(DEPENDENCIES) or result['dependency_objects']!=dependencies['objects']:
            raise RuntimeError('Original word40 dependency objects differ')
        for module in DEPENDENCIES:
            rel=module.replace('.','/')
            read('sources/'+rel+'.lean.txt',dependencies['sources'][module])
            read('objects/'+rel+'.olean',dependencies['objects'][module])
        runtime=obj('runtime-bindings.json')
        if (runtime['checker_commit']!=old['runtime']['checker_commit']
            or runtime['manifest_sha256']!=old['runtime']['manifest_sha256']):
            raise RuntimeError('Original runtime binding mismatch')
        manifest=json.loads(read('runtime_manifest.json',old['runtime']['manifest_sha256']))
        records={r['path']:r for r in manifest['files']}
        if len(records)!=len(manifest['files']):raise RuntimeError('Duplicate runtime manifest entry')
        selected=runtime['selected']
        if (len({r['path'] for r in selected})!=len(selected)
            or any(records.get(r['path'])!=r for r in selected)):
            raise RuntimeError('Original selected runtime record mismatch')
        for role in ['lean','checker']:
            path=old['runtime'][role+'_path']
            if records[path]['sha256']!=old['runtime'][role+'_sha256'] or records[path] not in selected:
                raise RuntimeError('Original executable identity mismatch')
        if not any(r['provider']==old['archives']['runtime'] and r['sha256']==old['archives']['runtime']['sha256']
                   for r in runtime['providers']):
            raise RuntimeError('Original runtime artifact provider mismatch')
        if [t['module'] for t in old['targets']]!=TARGETS or [t['module'] for t in current['targets']]!=TARGETS:
            raise RuntimeError('Word40 target inventory differs from the reviewed four modules')
        old_targets={t['module']:t for t in old['targets']}
        new_targets={t['module']:t for t in current['targets']}
        if len(old_targets)!=len(old['targets']) or len(new_targets)!=len(current['targets']):
            raise RuntimeError('Duplicate target module')
        requested=expected['modules']; count=len(requested)
        if (count==0 or requested!=[t['module'] for t in old['targets'][:count]]
            or requested!=[t['module'] for t in current['targets'][:count]]
            or set(expected['object_hashes'])!=set(requested)):
            raise RuntimeError('Reuse must be the exact explicitly pinned prefix')
        source_hashes={**dependencies['sources'],**{m:t['sha256'] for m,t in old_targets.items()}}
        for m,t in old_targets.items():
            read('sources/'+m.replace('.','/')+'.lean.txt',t['sha256'])
        accepted=[]; objects=dict(dependencies['objects']); inherited_evidence={}; nested_report=None
        for index,m in enumerate(requested,1):
            t,n=old_targets[m],new_targets[m]
            for key in ['sha256','bytes','imports','endpoints']:
                if t[key]!=n[key]:raise RuntimeError('Accepted target or dependency source changed: '+m)
            if any(d not in objects and d!='Init' and not d.startswith('Init.') for d in t['imports']):
                raise RuntimeError('Prior target dependency is outside the accepted prefix')
            rel=m.replace('.','/'); member='objects/'+rel+'.olean'
            object_sha=digest_bytes(read(member))
            if object_sha!=expected['object_hashes'][m] or result['target_objects'].get(m)!=object_sha:
                raise RuntimeError('Original object pin mismatch: '+m)
            if m in result.get('reused_targets',{}):
                origin=old.get('reuse_word40')
                if (not isinstance(origin,dict) or m not in origin['modules']
                    or int(origin['run_id'])>=int(expected['run_id'])):
                    raise RuntimeError('Invalid inherited acceptance origin')
                nested_member='prior-word40/'+str(origin['run_id'])+'/original-artifact.zip'
                if nested_report is None:
                    nested_report=inspect_word40_prior(read(nested_member),origin,old,dependencies,_depth+1)
                    if obj('word40-prefix-reuse.json')!=nested_report:
                        raise RuntimeError('Original recursive acceptance report differs')
                inherited=next((x for x in nested_report['modules'] if x['module']==m),None)
                if (inherited is None or result['reused_targets'][m]!=inherited
                    or inherited['source_sha256']!=t['sha256'] or inherited['object_sha256']!=object_sha):
                    raise RuntimeError('Inherited source/object/acceptance mismatch')
                objects[m]=object_sha
                accepted.append(inherited)
                inherited_evidence[m]={'origin':origin,'original_artifact_member':nested_member,
                    'nested_evidence':nested_report.get('inherited_evidence',{})}
                continue
            record=obj(f'{index:02d}-module-acceptance.json')
            if (record['status']!='FULLY_ACCEPTED_MODULE' or record['module']!=m
                or record['source_sha256']!=t['sha256'] or record['object_sha256']!=object_sha
                or record['endpoints']!=t['endpoints'] or set(record['allowed_axioms'])!=ALLOWED
                or result['accepted_targets'].get(m)!=record):
                raise RuntimeError('Original per-module acceptance identity mismatch')
            before=dict(objects); objects[m]=object_sha
            if record['dependency_object_bindings']!=objects:raise RuntimeError('Accepted object-prefix binding mismatch')
            audit_source='import '+m+'\n\nset_option autoImplicit false\nset_option Elab.async false\n'
            audit_source+=''.join('#check @'+e+'\n#print axioms '+e+'\n' for e in t['endpoints'])
            if read(f'ImportedAudit{index:02d}.lean.txt',record['audit_source_sha256'])!=audit_source.encode():
                raise RuntimeError('Original imported type/axiom audit source changed')
            receipts={kind:f'{index:02d}-{kind}.json' for kind in ['compile','replay','imported-audit']}
            if set(record['receipts'])!=set(receipts):raise RuntimeError('Acceptance receipt inventory mismatch')
            audit_axioms=None
            for kind,path in receipts.items():
                ref=record['receipts'][kind]
                if ref['path']!=path:raise RuntimeError('Acceptance receipt path mismatch')
                receipt=json.loads(read(path,ref['sha256']))
                name=path[:-5]
                if (receipt['stage']!=name or receipt['kind']!=('audit' if kind=='imported-audit' else kind)
                    or receipt['module']!=m or receipt['status']!='PASSED'
                    or type(receipt['exit_code']) is not int or receipt['exit_code']!=0
                    or receipt['timed_out'] is not False or receipt['error_class'] is not None
                    or 'integrity_error' in receipt):
                    raise RuntimeError('Original native stage did not genuinely pass: '+name)
                if (receipt['policy']!=old['policy'] or len(receipt['cpu_affinity'])!=1
                    or receipt['source_hashes']!=source_hashes
                    or receipt['prior_objects']!=(before if kind=='compile' else objects)):
                    raise RuntimeError('Original stage source, objects or resource policy mismatch: '+name)
                cwd=PurePosixPath(receipt['cwd'])
                if cwd.name!='work' or cwd.parent.name!='p196-r75-word40-'+str(expected['run_id']):
                    raise RuntimeError('Original stage allocation directory mismatch')
                lean=str(cwd.parent/'tools'/old['runtime']['lean_path'])
                checker=str(cwd.parent/'tools'/old['runtime']['checker_path'])
                commands={'compile':[lean,*FLAGS,'-o',rel+'.olean',rel+'.lean'],
                          'replay':[checker,'--verbose',m],
                          'imported-audit':[lean,*FLAGS,f'ImportedAudit{index:02d}.lean']}
                if receipt['command']!=commands[kind]:raise RuntimeError('Original native command mismatch')
                raw=read('logs/'+name+'.log',receipt['log_sha256']).decode(errors='strict')
                if re.search(r'\bwarning:',raw):raise RuntimeError('Successful original stage contains warning')
                if kind=='compile' and receipt.get('produced_object_sha256')!=object_sha:
                    raise RuntimeError('Strict compilation produced a different object')
                if kind=='imported-audit':
                    audit_axioms=axioms(raw)
                    if (receipt['log_sha256']!=record['audit_log_sha256']
                        or audit_axioms!=record['observed_axioms'] or set(audit_axioms)!=set(t['endpoints'])
                        or any(not set(v)<=ALLOWED for v in audit_axioms.values())):
                        raise RuntimeError('Original imported axiom audit mismatch')
            accepted.append({'module':m,'status':'REUSED_ORIGINAL_FULLY_ACCEPTED_WORD40_MODULE',
                'source_sha256':t['sha256'],'object_sha256':object_sha,'object_member':member,
                'original_acceptance':record,'original_acceptance_member':f'{index:02d}-module-acceptance.json',
                'endpoints':t['endpoints'],'observed_axioms':audit_axioms})
        report={'status':'ORIGINAL_WORD40_ACCEPTED_PREFIX_VALIDATED_NO_NATIVE','prior':expected,
                'original_result_status':result['status'],'modules':accepted}
        if inherited_evidence:report['inherited_evidence']=inherited_evidence
        return report


def load_word40_prior(archive_path, expected, current, dependencies, work, out):
    """Copy only validated prefix objects; retain the original failed attempt ZIP.
    No compilation, checker execution, inferred success or audit regeneration.
    """
    work,out=Path(work),Path(out)
    prior=out/'prior-word40'/str(expected['run_id']); prior.mkdir(parents=True,exist_ok=False)
    retained=prior/'original-artifact.zip'; shutil.copyfile(archive_path,retained)
    report=inspect_word40_prior(retained,expected,current,dependencies)
    with zipfile.ZipFile(retained) as archive:
        for item in report['modules']:
            m=item['module']; rel=Path(m.replace('.','/')+'.olean')
            source=work/rel.with_suffix('.lean')
            if digest_file(source)!=item['source_sha256']:raise RuntimeError('Current staged source changed')
            data=archive.read(item['object_member'])
            if digest_bytes(data)!=item['object_sha256']:raise RuntimeError('Original object changed during load')
            for target in [work/rel,out/'objects'/rel]:
                target.parent.mkdir(parents=True,exist_ok=True)
                with target.open('xb') as stream:stream.write(data)
                if digest_file(target)!=item['object_sha256']:raise RuntimeError('Loaded object differs')
    (out/'word40-prefix-reuse.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    return report
