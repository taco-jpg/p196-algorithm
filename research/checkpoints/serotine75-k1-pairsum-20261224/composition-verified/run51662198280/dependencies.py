"""Read exact original dependency evidence. No native execution or remote writes."""
from pathlib import Path, PurePosixPath
import json,re,tarfile,zipfile
from prior_reuse import ALLOWED,FLAGS,axioms,digest_bytes,digest_file,inspect_prior


def inspect_root7(path,expected,runtime):
    path=Path(path)
    if path.stat().st_size!=expected['archive_bytes'] or digest_file(path)!=expected['archive_sha256']:
        raise RuntimeError('Original root7 archive identity mismatch')
    with tarfile.open(path,'r:gz') as archive:
        infos=archive.getmembers();names=[x.name for x in infos]
        if len(names)!=len(set(names)):raise RuntimeError('Duplicate root7 evidence member')
        for info in infos:
            p=PurePosixPath(info.name)
            if (p.is_absolute() or '..' in p.parts or '\\' in info.name or not info.isfile()
                or info.size>64*1024**2):raise RuntimeError('Invalid root7 evidence member')
        def read(name,sha=None):
            data=archive.extractfile(archive.getmember(name)).read()
            if sha is not None and digest_bytes(data)!=sha:raise RuntimeError('Root7 evidence hash mismatch: '+name)
            return data
        def obj(name):return json.loads(read(name))
        manifest=json.loads(read('accepted_dependency_manifest.json',expected['manifest_sha256']))
        if (manifest['lean_version']!='4.19.0' or set(manifest['allowed_axioms'])!=ALLOWED
            or manifest['module_count']!=3 or manifest['endpoint_count']!=10
            or manifest['provider']['immutable_checkpoint_commit']!=expected['checkpoint_commit']):
            raise RuntimeError('Root7 original scope/identity mismatch')
        files={f['path']:f for f in manifest['files']}
        if len(files)!=len(manifest['files']) or set(names)!=(set(files)|{'accepted_dependency_manifest.json'}):
            raise RuntimeError('Root7 exact archive inventory mismatch')
        for name,entry in files.items():
            data=read(name,entry['sha256'])
            if len(data)!=entry['bytes']:raise RuntimeError('Root7 evidence byte count mismatch')
        original=obj('provider/MANIFEST.json')
        original_files={f['path']:f for f in original['files']}
        if original['source_candidate_commit']!=expected['checkpoint_commit']:
            raise RuntimeError('Root7 original publication differs')
        for f in files.values():
            if f['matches_original_provider_manifest']:
                old=original_files[f['original_provider_relative_path']]
                if old['sha256']!=f['sha256'] or old['bytes']!=f['bytes']:
                    raise RuntimeError('Root7 original provider manifest binding differs')
        identity=obj('provider/review/tool_identity.json')
        if (identity['checker_source_commit']!=runtime['checker_commit']
            or identity['export_manifest']['sha256']!=runtime['manifest_sha256']
            or identity['toolchain']!='leanprover/lean4:v4.19.0'):
            raise RuntimeError('Root7 original runtime provenance mismatch')
        executables={}
        for role in ['lean','checker']:
            selected=[f for f in identity['files'] if f['path'].endswith('/'+runtime[role+'_path'])]
            if len(selected)!=1 or selected[0]['sha256']!=runtime[role+'_sha256']:
                raise RuntimeError('Root7 original executable differs')
            executables[role]=selected[0]['path']
        oldroot=PurePosixPath(manifest['provider']['local_original_root'])
        compiles=obj('provider/compiler_receipts.json')
        verified={};bindings={};records=[]
        def receipt_logs(receipt):
            if receipt['returncode']!=0 or receipt['wall_timeout'] is not False:
                raise RuntimeError('Original root7 stage did not pass')
            texts=[]
            for stream in ['stdout','stderr']:
                item=receipt[stream]
                name='provider/'+str(PurePosixPath(item['path']).relative_to(oldroot))
                data=read(name,item['sha256'])
                if len(data)!=item['bytes']:raise RuntimeError('Original root7 log size differs')
                texts.append(data.decode(errors='strict'))
            if re.search(r'\bwarning:', '\n'.join(texts)):
                raise RuntimeError('Original successful root7 stage contains warning')
            return '\n'.join(texts)
        for t in manifest['modules']:
            m=t['module'];short=m.rsplit('.',1)[1]
            if m in verified:raise RuntimeError('Duplicate root7 dependency')
            source=read(t['source_path'],t['source_sha256']);object_data=read(t['object_path'],t['object_sha256'])
            if len(source)!=t['source_bytes'] or len(object_data)!=t['object_bytes']:
                raise RuntimeError('Root7 source/object byte count differs')
            if re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe)\b',source.decode()):
                raise RuntimeError('Prohibited token in accepted dependency source')
            imports=re.findall(r'(?m)^import\s+([\w.]+)\s*$',source.decode())
            if imports!=t['imports'] or any(d not in verified and d!='Init' and not d.startswith('Init.') for d in imports):
                raise RuntimeError('Root7 source import closure mismatch')
            spec=t['original_compile'];selected=[r for r in compiles if r['stage']==spec['stage']]
            if len(selected)!=1:raise RuntimeError('Original successful compile receipt absent')
            compile_receipt=selected[0];argv=compile_receipt['command']
            warning_flag='-DwarningAsError=true' in argv
            if (compile_receipt['status']!='PASS' or compile_receipt['returncode']!=0
                or compile_receipt['warning_as_error'] is not warning_flag
                or spec['warning_as_error'] is not warning_flag or argv[0]!=executables['lean']
                or '-j1' not in argv or argv[-3]!='-o'):
                raise RuntimeError('Root7 historical compile receipt mismatch')
            for operand,suffix in [(argv[-2],'.olean'),(argv[-1],'.lean')]:
                actual=PurePosixPath(operand)
                if not actual.is_absolute():actual=PurePosixPath(compile_receipt['cwd'])/actual
                if actual!=oldroot/'lean'/(m.replace('.','/')+suffix):
                    raise RuntimeError('Original compile source/object path mismatch')
            raw=read(spec['log_path'],spec['log_sha256']).decode()
            if compile_receipt['log_sha256']!=spec['log_sha256'] or re.search(r'\bwarning:',raw):
                raise RuntimeError('Original successful compile log mismatch')
            if warning_flag!=(short!='Norm'):
                raise RuntimeError('Historical Norm warning-policy distinction changed')
            replay_spec=t['official_replay']
            binding=json.loads(read(replay_spec['binding_path'],replay_spec['binding_sha256']))
            replay=obj(replay_spec['receipt_path']);receipt_logs(replay)
            if (binding['status']!='PASS' or binding['module']!=m or binding['replay']!=replay
                or binding['source_and_object_unchanged'] is not True
                or binding['checker_source_commit']!=runtime['checker_commit']
                or binding['checker_binary']['sha256']!=runtime['checker_sha256']
                or replay['argv']!=[executables['checker'],'-v',m]):
                raise RuntimeError('Root7 original official replay identity mismatch')
            for prefix in ['source','object']:
                for moment in ['before','after']:
                    entry=binding[prefix+'_'+moment]
                    if entry['sha256']!=t[prefix+'_sha256'] or entry['bytes']!=t[prefix+'_bytes']:
                        raise RuntimeError('Root7 SAME-object replay binding differs')
            if short=='Bounds':
                norm='P196.K1MaskNormalization.Norm'
                if binding['norm_dependency_unchanged'] is not True or binding['norm_replay_receipt']['sha256']!=bindings[norm]:
                    raise RuntimeError('Bounds original Norm dependency binding differs')
            if short=='Word64':
                deps=binding['dependencies']
                if binding['dependencies_unchanged'] is not True or {d['module'] for d in deps}!=set(verified):
                    raise RuntimeError('Word64 original dependency inventory differs')
                for dep in deps:
                    previous=verified[dep['module']]
                    if (dep['source']['sha256']!=previous['source_sha256']
                        or dep['object']['sha256']!=previous['object_sha256']
                        or dep['replay_receipt']['sha256']!=bindings[dep['module']]):
                        raise RuntimeError('Word64 original dependency identity differs')
            audit_spec=t['imported_endpoint_audit']
            audit=json.loads(read(audit_spec['receipt_path'],audit_spec['receipt_sha256']))
            audit_raw=receipt_logs(audit);observed=axioms(audit_raw)
            audit_source=read(audit_spec['audit_source']).decode()
            endpoints=list(audit_spec['observed_axioms'])
            audit_flags=['-j1','-DwarningAsError=true'] if short=='Word64' else []
            if (audit['argv']!=[executables['lean'],*audit_flags,PurePosixPath(audit_spec['audit_source']).name]
                or re.findall(r'(?m)^import\s+([\w.]+)\s*$',audit_source)!=[m]
                or re.findall(r'(?m)^#check\s+@?([\w.]+)\s*$',audit_source)!=endpoints
                or re.findall(r'(?m)^#print axioms\s+([\w.]+)\s*$',audit_source)!=endpoints
                or observed!=audit_spec['observed_axioms'] or any(not set(v)<=ALLOWED for v in observed.values())):
                raise RuntimeError('Root7 original imported type/axiom audit differs')
            verified[m]=t;bindings[m]=replay_spec['binding_sha256']
            records.append({'module':m,'status':'REUSED_ORIGINAL_ROOT7_ACCEPTED_MODULE',
                'source_member':t['source_path'],'source_sha256':t['source_sha256'],
                'object_member':t['object_path'],'object_sha256':t['object_sha256'],
                'imports':t['imports'],'endpoints':endpoints,'observed_axioms':observed,
                'original_compile_receipt':compile_receipt,
                'original_replay_binding_sha256':replay_spec['binding_sha256'],
                'original_imported_audit_receipt_sha256':audit_spec['receipt_sha256']})
        if [x['module'] for x in records]!=expected['modules']:
            raise RuntimeError('Root7 accepted module order differs')
        return {'status':'ROOT7_EXISTING_EVIDENCE_VALIDATED_NO_NATIVE','origin':expected,'modules':records}


def inspect_own(path,expected,proof_targets,runtime,runtime_archive,policy):
    """Require the genuine successful final22 gate, including inherited receipts."""
    if digest_file(path)!=expected['artifact_sha256']:
        raise RuntimeError('Original own-module artifact hash mismatch')
    with zipfile.ZipFile(path) as archive:
        result=json.loads(archive.read('result.json'))
        if result['status']!='PASSED_ALL_TARGETS_AND_IMPORTED_AXIOMS' or result['failure'] is not None:
            raise RuntimeError('Own-module original final22 gate is not successful')
    current={'runtime':runtime,'archives':{'runtime':runtime_archive},'policy':policy,
             'dependencies':[],'targets':proof_targets}
    report=inspect_prior(path,expected,current)
    if len(report['modules'])!=3 or [t['module'] for t in proof_targets]!=expected['modules']:
        raise RuntimeError('Expected exactly three accepted original own modules')
    with zipfile.ZipFile(path) as archive:
        def read(name,sha=None):
            info=archive.getinfo(name)
            if info.is_dir() or info.file_size>64*1024**2:raise RuntimeError('Invalid final22 evidence member')
            data=archive.read(name)
            if sha is not None and digest_bytes(data)!=sha:raise RuntimeError('Final22 evidence hash mismatch')
            return data
        manifest=json.loads(read('manifest.json',expected['manifest_sha256']))
        stage=json.loads(read('imported-audit.json'))
        objects={t['module']:t['object_sha256'] for t in report['modules']}
        sources={t['module']:t['sha256'] for t in proof_targets}
        cwd=PurePosixPath(stage['cwd'])
        if cwd.name!='work' or cwd.parent.name!='p196-r75-'+str(expected['run_id']):
            raise RuntimeError('Original final22 allocation differs')
        command=[str(cwd.parent/'tools'/runtime['lean_path']),*FLAGS,'ImportedAudit.lean']
        if (stage['stage']!='imported-audit' or stage['kind']!='audit' or stage['module'] is not None
            or stage['status']!='PASSED' or type(stage['exit_code']) is not int or stage['exit_code']!=0
            or stage['timed_out'] is not False or stage['error_class'] is not None or 'integrity_error' in stage
            or stage['command']!=command or stage['policy']!=policy or len(stage['cpu_affinity'])!=1
            or stage['source_hashes']!=sources or stage['prior_objects']!=objects):
            raise RuntimeError('Original final22 imported stage did not genuinely pass')
        endpoints=manifest['endpoints']
        source=''.join('import '+t['module']+'\n' for t in proof_targets)
        source+='\nset_option autoImplicit false\nset_option Elab.async false\n'
        source+=''.join('#check @'+e+'\n#print axioms '+e+'\n' for e in endpoints)
        if read('ImportedAudit.lean.txt')!=source.encode() or len(endpoints)!=22 or len(set(endpoints))!=22:
            raise RuntimeError('Original final22 type/axiom audit source differs')
        raw=read('logs/imported-audit.log',stage['log_sha256']).decode(errors='strict')
        observed=axioms(raw);audit=json.loads(read('axiom-audit.json'))
        if (re.search(r'\bwarning:',raw) or audit['status']!='PASSED'
            or audit['expected']!=endpoints or audit['observed']!=observed or set(observed)!=set(endpoints)
            or set(audit['allowed'])!=ALLOWED or any(not set(v)<=ALLOWED for v in observed.values())
            or audit['objects']!=objects or result['target_objects']!=objects
            or result['imported_axioms']!=observed):
            raise RuntimeError('Original final22 imported axiom result differs')
        report['status']='OWN3_EXISTING_FINAL22_EVIDENCE_VALIDATED_NO_NATIVE'
        report['final_imported_audit']={'receipt_sha256':digest_bytes(read('imported-audit.json')),
            'log_sha256':stage['log_sha256'],'source_sha256':digest_bytes(read('ImportedAudit.lean.txt')),
            'endpoints':endpoints,'observed_axioms':observed}
        return report


def load_dependencies(inputs,config,work,out):
    """Install six existing source/object pairs and retain both original archives."""
    import shutil
    work,out=Path(work),Path(out);specs=config['accepted_dependencies']
    retained=out/'dependencies';retained.mkdir(exist_ok=False)
    paths={}
    for group in ['root7','own']:
        spec=specs[group];key=spec['archive'];provider=config['archives'][key]
        wanted=spec['archive_sha256'] if group=='root7' else spec['artifact_sha256']
        if provider['sha256']!=wanted:raise RuntimeError('Dependency transport hash differs')
        if group=='own' and (provider['kind']!='artifact' or provider['artifact_id']!=spec['artifact_id']
            or provider['run_id']!=spec['run_id'] or provider['source_commit']!=spec['carrier_commit']):
            raise RuntimeError('Own dependency artifact transport origin differs')
        path=inputs.archive(key)
        target=retained/(group+('.tar.gz' if group=='root7' else '.zip'))
        shutil.copyfile(path,target);paths[group]=target
    reports={'root7':inspect_root7(paths['root7'],specs['root7'],config['runtime']),
        'own':inspect_own(paths['own'],specs['own'],config['own_dependency_targets'],
            config['runtime'],config['archives']['runtime'],config['policy'])}
    sources,objects={},{}
    for group in ['root7','own']:
        handle=tarfile.open(paths[group],'r:gz') if group=='root7' else zipfile.ZipFile(paths[group])
        with handle:
            for item in reports[group]['modules']:
                m=item['module'];rel=Path(m.replace('.','/'))
                if m in sources:raise RuntimeError('Duplicate accepted dependency module')
                member=item.get('source_member','sources/'+str(rel)+'.lean.txt')
                read=lambda name:handle.extractfile(name).read() if group=='root7' else handle.read(name)
                source,object_data=read(member),read(item['object_member'])
                if digest_bytes(source)!=item['source_sha256'] or digest_bytes(object_data)!=item['object_sha256']:
                    raise RuntimeError('Accepted dependency bytes changed during installation')
                for target,data in [(work/rel.with_suffix('.lean'),source),(work/rel.with_suffix('.olean'),object_data),
                    (out/'sources'/rel.with_suffix('.lean.txt'),source),(out/'objects'/rel.with_suffix('.olean'),object_data)]:
                    target.parent.mkdir(parents=True,exist_ok=True)
                    with target.open('xb') as stream:stream.write(data)
                sources[m]=item['source_sha256'];objects[m]=item['object_sha256']
    if len(sources)!=6:raise RuntimeError('Composition requires exactly six accepted dependencies')
    report={'status':'SIX_ORIGINAL_ACCEPTED_DEPENDENCIES_LOADED_NO_NATIVE',
            'sources':sources,'objects':objects,'groups':reports,'dependency_compilations':0,'dependency_replays':0}
    (out/'dependency-bindings.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    return report
