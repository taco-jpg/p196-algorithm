"""Project exactly six imports after validating their original archived proof lineage."""
from pathlib import Path
import hashlib,json,re,shutil,zipfile
from runtime_inputs import check,digest
from word_dependencies import inspect_dependencies
MODULES=['P196.K1MaskNormalization.Norm','P196.K1MaskNormalization.ClearBit',
 'P196.K1MaskNormalization.PairSum','P196.K1WindowRetention.Scans',
 'P196.K1WindowRetention.Step','P196.K1WindowRetention.Horizon']
ORIGIN_SHA='f8ddf2fa7516b4a256b57b501f19cefa0d689573d2b043158e239e985f1b6567'
FILES={'root7':'root7.tar.gz','own':'own.zip','nat12':'nat12.zip'}
def h(raw):return hashlib.sha256(raw).hexdigest()
def inspect_six(archive,config,paths):
    archive=Path(archive);check(archive,ORIGIN_SHA)
    if archive.stat().st_size!=8763842:raise RuntimeError('Original artifact size differs')
    with zipfile.ZipFile(archive) as z:
        if len(z.namelist())!=92 or len(set(z.namelist()))!=92:raise RuntimeError('Original inventory differs')
        raw=z.read('manifest.json')
        if h(raw)!='81e49440549406777e86f0d0971f16c0f0ff9331daf3251926deeb8c1b1531ee':raise RuntimeError('Original manifest differs')
        old=json.loads(raw)
        if old['runtime']!=config['runtime'] or old['archives']['runtime']!=config['archives']['runtime']:
            raise RuntimeError('Original runtime provider or identities changed')
        for group,name in FILES.items():
            raw=z.read('dependencies/'+name);want=old['archives'][group]['sha256']
            if h(raw)!=want or Path(paths[group]).stat().st_size!=len(raw):raise RuntimeError('Prior archive differs')
            check(paths[group],want)
        lineage=inspect_dependencies(paths['root7'],paths['own'],paths['nat12'],old)
        archived=z.read('dependency-bindings.json')
        if h(archived)!='13b6281e763cc5c6ad18cfb35ad0426e9dad3d7b0e001503c9a797437f6e3c8b' or lineage!=json.loads(archived):
            raise RuntimeError('Original accepted lineage differs')
        selected=config['expected_dependency_bindings']
        if [x['module'] for x in selected]!=MODULES:raise RuntimeError('Exactly six imports required')
        old_by={x['module']:x for x in old['expected_dependency_bindings']}
        for x in selected:
            module=x['module'];stem=module.replace('.','/')
            source=z.read('sources/'+stem+'.lean.txt');obj=z.read('objects/'+stem+'.olean')
            if (x!=old_by[module] or h(source)!=x['source_sha256'] or h(obj)!=x['object_sha256']
                or len(source)!=x['source_bytes'] or len(obj)!=x['object_bytes']
                or lineage['sources'][module]!=x['source_sha256'] or lineage['objects'][module]!=x['object_sha256']
                or re.findall(r'(?m)^import\s+([\w.]+)\s*$',source.decode())!=x['imports']):
                raise RuntimeError('Selected original source/object/import identity differs')
            if any(d not in MODULES and d!='Init' and not d.startswith('Init.') for d in x['imports']):
                raise RuntimeError('Six-module import closure is not closed')
        return {'status':'SIX_ORIGINAL_ACCEPTED_IMPORTS_VALIDATED_NO_NATIVE',
          'origin':config['archives']['original_word_artifact'],'project_modules':MODULES,'modules':selected,
          'sources':{x['module']:x['source_sha256'] for x in selected},
          'objects':{x['module']:x['object_sha256'] for x in selected},
          'historical_nine_module_lineage_sha256':h(archived),
          'historical_validation_modules':lineage['project_modules'],
          'dependency_compilations':0,'dependency_replays':0,'historical_qualification':config['historical_qualification']}
def load_six(inputs,config,work,out):
    work,out=Path(work),Path(out);spec=config['archives']['original_word_artifact']
    if (spec['kind']!='artifact' or spec['format']!='zip' or spec['artifact_id']!=17801671683
        or spec['run_id']!=51667777737 or spec['source_commit']!='1d0ecb7a8bf3e6c5631b97e5eb3b858a16c6e674'
        or spec['sha256']!=ORIGIN_SHA):raise RuntimeError('Wrong dependency artifact provider')
    source=inputs.archive('original_word_artifact');check(source,ORIGIN_SHA)
    origin=out/'dependency-origin';origin.mkdir(exist_ok=False)
    archive=origin/'original-artifact.zip';shutil.copyfile(source,archive)
    prior=out/'dependencies';prior.mkdir(exist_ok=False);paths={}
    with zipfile.ZipFile(archive) as z:
        for group,name in FILES.items():
            p=prior/name
            with p.open('xb') as f:f.write(z.read('dependencies/'+name))
            paths[group]=p
    report=inspect_six(archive,config,paths)
    with zipfile.ZipFile(archive) as z:
        for x in report['modules']:
            stem=x['module'].replace('.','/')
            source=z.read('sources/'+stem+'.lean.txt');obj=z.read('objects/'+stem+'.olean')
            for p,raw in [(work/(stem+'.lean'),source),(work/(stem+'.olean'),obj),
                          (out/'sources'/(stem+'.lean.txt'),source),(out/'objects'/(stem+'.olean'),obj)]:
                p.parent.mkdir(parents=True,exist_ok=True)
                with p.open('xb') as f:f.write(raw)
        for name in ['manifest.json','dependency-bindings.json','runtime-bindings.json','runtime_manifest.json','result.json']:
            (origin/name).write_bytes(z.read(name))
    if {str(p.relative_to(work)) for p in work.rglob('*.olean')}!={m.replace('.','/')+'.olean' for m in MODULES}:
        raise RuntimeError('Only the six project dependency objects may be installed')
    (out/'dependency-bindings.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    return report
