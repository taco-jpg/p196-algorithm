"""Reuse exactly seven accepted pairs from the original successful Loaded11 artifact."""
from pathlib import Path
import hashlib,json,re,shutil,zipfile
from runtime_inputs import check,relative

MODULES=['P196.K1MaskNormalization.Norm','P196.K1MaskNormalization.ClearBit',
 'P196.K1MaskNormalization.PairSum','P196.K1WindowRetention.Scans',
 'P196.K1WindowRetention.Step','P196.K1WindowRetention.Horizon',
 'P196.K1WindowRetention.LoadedTables']
LOADED=MODULES[-1]
ORIGIN_SHA='c478a0fe898a9820a013e33ab2d653db84be3c4cf846bb9e212b4ef578089924'
ORIGIN_BYTES=17281644
ORIGIN_COMMIT='487a661c3d2cf2c0848ed63fdf033e71049622f2'
ORIGIN_MANIFEST='341bbfa9b63c558010f5179897be44cf0abc983d8a9694fbe52a13be00f32a49'
LOADED_SOURCE='39803ef46b40b1b6bc87d6b54be4017af669a444377dd8815303fcbe18daf84d'
LOADED_OBJECT='1e068726f8aaf3008fd52760ba5933c0e914a2109ccfb6683afad5fe3f99849c'
LOADED_AUDIT='42a58e204bcb91c342baaf4e74a6408f6e495717499c3b4cb7e3f6332edd8cdf'
FLAGS=['-j1','-s65536','-DautoImplicit=false','-DElab.async=false','-DwarningAsError=true']
RETAIN=['packet-source/manifest.json','packet-source/gate.py','workflow.yml.txt',
 '01-compile.json','02-replay.json','03-imported-audit.json',
 'logs/01-compile.log','logs/02-replay.log','logs/03-imported-audit.log',
 'result.json','workflow-outcomes.json','loaded11-acceptance.json','axiom-audit.json',
 'before-bindings.json','after-bindings.json','ImportedAudit.lean.txt','dependency-bindings.json']

def h(raw):return hashlib.sha256(raw).hexdigest()
def require(ok,message):
    if not ok:raise RuntimeError(message)

def inspect_seven(archive,config):
    archive=Path(archive);check(archive,ORIGIN_SHA)
    require(archive.stat().st_size==ORIGIN_BYTES,'Accepted Loaded11 archive size differs')
    spec=config['archives']['loaded11']
    require(spec['kind']=='artifact' and spec['format']=='zip' and spec['artifact_id']==17806153052
      and spec['run_id']==51680732175 and spec['source_commit']==ORIGIN_COMMIT
      and spec['sha256']==ORIGIN_SHA,'Wrong accepted Loaded11 artifact provider')
    with zipfile.ZipFile(archive) as z:
        names=z.namelist()
        require(len(names)==len(set(names))==70,'Accepted Loaded11 member inventory differs')
        for name in names:relative(name)
        raw=z.read('packet-source/manifest.json')
        require(h(raw)==ORIGIN_MANIFEST,'Accepted Loaded11 manifest differs')
        old=json.loads(raw)
        require(old['runtime']==config['runtime'] and old['archives']['runtime']==config['archives']['runtime'],
          'Original compiler/checker runtime provider or identities changed')
        result=json.loads(z.read('result.json'));accept=json.loads(z.read('loaded11-acceptance.json'))
        before=json.loads(z.read('before-bindings.json'));after=json.loads(z.read('after-bindings.json'))
        audit=json.loads(z.read('axiom-audit.json'));workflow=json.loads(z.read('workflow-outcomes.json'))
        selected=config['expected_dependency_bindings']
        require([x['module'] for x in selected]==MODULES,'Exactly seven accepted imports required')
        sources={x['module']:x['source_sha256'] for x in selected}
        objects={x['module']:x['object_sha256'] for x in selected}
        six_sources={m:sources[m] for m in MODULES[:-1]};six_objects={m:objects[m] for m in MODULES[:-1]}
        require(sources[LOADED]==LOADED_SOURCE and objects[LOADED]==LOADED_OBJECT,'Accepted Loaded11 pair differs')
        require(result['status']=='PASSED_LOADED11_COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS'
          and result['carrier_commit']==ORIGIN_COMMIT and result['allocation']=='github-actions:51680732175:1'
          and result['native_processes_started']==result['stages']==3
          and result['dependency_compilations']==result['dependency_replays']==0
          and result['source_hashes']==sources and result['object_hashes']==objects
          and result['target_object_sha256']==LOADED_OBJECT and result['failure'] is None,
          'Genuine accepted Loaded11 terminal result is required')
        require(workflow['controls']==workflow['gate']=='success' and workflow['carrier_commit']==ORIGIN_COMMIT,
          'Accepted Loaded11 workflow did not complete successfully')
        require(before=={'sources':sources,'objects':six_objects,'audit_sha256':LOADED_AUDIT}
          and after=={'sources':sources,'objects':objects,'audit_sha256':LOADED_AUDIT},
          'Original seven-pair before/after bindings differ')
        require(accept['status']=='COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS_ACCEPTED'
          and accept['module']==LOADED and accept['source_sha256']==LOADED_SOURCE
          and accept['object_sha256']==LOADED_OBJECT and accept['dependency_source_hashes']==six_sources
          and accept['dependency_object_hashes']==six_objects and accept['executed_audit_sha256']==LOADED_AUDIT,
          'Original Loaded11 same-object acceptance differs')
        endpoints=old['endpoints'];allowed={'propext','Classical.choice','Quot.sound'}
        require(len(endpoints)==11 and accept['endpoints']==endpoints and audit['expected']==endpoints
          and audit['status']=='PASSED' and audit['objects']==objects
          and accept['observed_axioms']==audit['observed']==result['imported_axioms']
          and set(audit['observed'])==set(endpoints)
          and all(set(v)<=allowed for v in audit['observed'].values())
          and h(z.read('ImportedAudit.lean.txt'))==LOADED_AUDIT,'Original full11 audit binding differs')
        stem=LOADED.replace('.','/')
        stages=[]
        for name,kind,args,tool in [
          ('01-compile','compile',FLAGS+['-o',stem+'.olean',stem+'.lean'],'lean_path'),
          ('02-replay','replay',['--verbose',LOADED],'checker_path'),
          ('03-imported-audit','audit',FLAGS+['ImportedAudit.lean'],'lean_path')]:
            raw=z.read(name+'.json');r=json.loads(raw);log=z.read('logs/'+name+'.log')
            require(h(raw)==accept['receipts'][name] and r['stage']==name and r['kind']==kind
              and r['module']==LOADED and r['status']=='PASSED' and r['exit_code']==0
              and r['timed_out'] is False and r['error_class'] is None and 'integrity_error' not in r
              and r['command'][1:]==args and r['command'][0].endswith('/'+old['runtime'][tool])
              and r['source_hashes']==sources and r['prior_objects']==(six_objects if kind=='compile' else objects)
              and r['policy']==old['policy']==config['policy'] and len(r['cpu_affinity'])==1
              and 0<=r['seconds']<=30 and h(log)==r['log_sha256']
              and not re.search(rb'\b(?:warning:|error:|sorryAx|native_decide)',log),
              'Original actual stage, strict command, log or binding differs: '+name)
            if kind=='compile':require(r['produced_object_sha256']==LOADED_OBJECT,'Original produced object differs')
            stages.append(r)
        require(stages==result['stage_receipts'],'Actual original stage receipt array differs')
        old_by={x['module']:x for x in old['expected_dependency_bindings']}
        for x in selected:
            module=x['module'];stem=module.replace('.','/')
            source=z.read('sources/'+stem+'.lean.txt');obj=z.read('objects/'+stem+'.olean')
            require(h(source)==x['source_sha256'] and h(obj)==x['object_sha256']
              and len(source)==x['source_bytes'] and len(obj)==x['object_bytes']
              and re.findall(r'(?m)^import\s+([\w.]+)\s*$',source.decode())==x['imports'],
              'Original source/object/import identity differs: '+module)
            if module!=LOADED:require(x==old_by[module],'An original Nat pair specification changed')
            else:require(x['imports']==old['target']['imports'] and x['source_bytes']==old['target']['bytes'],
              'Accepted Loaded11 import/source specification differs')
            require(all(d in MODULES or d=='Init' or d.startswith('Init.') for d in x['imports']),
              'Seven-module project import closure is not closed')
        require({n for n in names if n.startswith('objects/')}==
          {'objects/'+m.replace('.','/')+'.olean' for m in MODULES},'Original project object inventory differs')
        inventory=[{'path':i.filename,'bytes':i.file_size,'crc32':i.CRC,'sha256':h(z.read(i.filename))}
                   for i in z.infolist()]
        return {'status':'SEVEN_ORIGINAL_ACCEPTED_IMPORTS_VALIDATED_NO_NATIVE',
          'origin':spec,'origin_bytes':ORIGIN_BYTES,'original_member_count':70,
          'accepted_serotine_event':4806,'project_modules':MODULES,'modules':selected,
          'sources':sources,'objects':objects,'original_stage_receipt_hashes':accept['receipts'],
          'original_manifest_sha256':ORIGIN_MANIFEST,'original_archive_inventory':inventory,
          'dependency_compilations':0,'dependency_replays':0,
          'historical_qualification':config['historical_qualification']}

def load_seven(inputs,config,work,out):
    work,out=Path(work),Path(out)
    source=inputs.archive('loaded11')
    report=inspect_seven(source,config)
    origin=out/'accepted-loaded11';origin.mkdir(exist_ok=False)
    shutil.copyfile(source,origin/'original_artifact.zip')
    with zipfile.ZipFile(source) as z:
        for x in report['modules']:
            stem=x['module'].replace('.','/')
            src=z.read('sources/'+stem+'.lean.txt');obj=z.read('objects/'+stem+'.olean')
            for p,raw in [(work/(stem+'.lean'),src),(work/(stem+'.olean'),obj),
                          (out/'sources'/(stem+'.lean.txt'),src),(out/'objects'/(stem+'.olean'),obj)]:
                p.parent.mkdir(parents=True,exist_ok=True)
                with p.open('xb') as f:f.write(raw)
        for name in RETAIN:
            p=origin/relative(name);p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(z.read(name))
    require({str(p.relative_to(work)) for p in work.rglob('*.olean')}==
      {m.replace('.','/')+'.olean' for m in MODULES},'Only seven accepted objects may be installed')
    (out/'dependency-bindings.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    return report
