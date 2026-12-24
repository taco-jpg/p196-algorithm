"""Install only Norm, ClearBit and PairSum from their genuine accepted evidence."""
from pathlib import Path
import json,shutil,tarfile,zipfile
from accepted_inputs import inspect_root7
from prior_reuse import inspect_prior,digest_bytes

MODULES=['P196.K1MaskNormalization.Norm','P196.K1MaskNormalization.ClearBit',
         'P196.K1MaskNormalization.PairSum']


def inspect_dependencies(norm_path,own_path,config):
    specs=config['accepted_dependencies']
    norm_all=inspect_root7(norm_path,specs['root7'],config['runtime'])
    legacy={'runtime':config['runtime'],'archives':{'runtime':config['archives']['runtime']},
            'policy':config['own_dependency_policy'],'dependencies':[],
            'targets':config['own_dependency_targets']}
    own=inspect_prior(own_path,specs['own'],legacy)
    norm=[r for r in norm_all['modules'] if r['module']==MODULES[0]]
    if len(norm)!=1 or [r['module'] for r in own['modules']]!=MODULES[1:]:
        raise RuntimeError('Window dependency selection differs from the exact minimal closure')
    selected=norm+own['modules']
    return {'status':'THREE_ORIGINAL_ACCEPTED_WINDOW_DEPENDENCIES_VALIDATED_NO_NATIVE',
            'modules':selected,'sources':{r['module']:r['source_sha256'] for r in selected},
            'objects':{r['module']:r['object_sha256'] for r in selected},
            'original_provenance':{'root7':norm_all,'own':own},
            'project_modules':MODULES,'dependency_compilations':0,'dependency_replays':0}


def load_dependencies(inputs,config,work,out):
    work,out=Path(work),Path(out);specs=config['accepted_dependencies']
    retained=out/'dependencies';retained.mkdir(exist_ok=False);paths={}
    for group in ['root7','own']:
        spec=specs[group];provider=config['archives'][spec['archive']]
        expected=spec['archive_sha256'] if group=='root7' else spec['artifact_sha256']
        if provider['sha256']!=expected:raise RuntimeError('Window dependency provider hash differs')
        if group=='own' and (provider['kind']!='artifact' or provider['artifact_id']!=spec['artifact_id']
            or provider['run_id']!=spec['run_id'] or provider['source_commit']!=spec['carrier_commit']):
            raise RuntimeError('Window own dependency artifact origin differs')
        path=inputs.archive(spec['archive'])
        target=retained/(group+('.tar.gz' if group=='root7' else '.zip'))
        shutil.copyfile(path,target);paths[group]=target
    report=inspect_dependencies(paths['root7'],paths['own'],config)
    for item in report['modules']:
        m=item['module'];rel=Path(m.replace('.','/'));group='root7' if m==MODULES[0] else 'own'
        handle=tarfile.open(paths[group],'r:gz') if group=='root7' else zipfile.ZipFile(paths[group])
        with handle:
            def read(name):return handle.extractfile(name).read() if group=='root7' else handle.read(name)
            source=read(item.get('source_member','sources/'+str(rel)+'.lean.txt'))
            obj=read(item['object_member'])
        if digest_bytes(source)!=item['source_sha256'] or digest_bytes(obj)!=item['object_sha256']:
            raise RuntimeError('Selected window dependency source/object differs')
        for target,data in [(work/rel.with_suffix('.lean'),source),(work/rel.with_suffix('.olean'),obj),
            (out/'sources'/rel.with_suffix('.lean.txt'),source),(out/'objects'/rel.with_suffix('.olean'),obj)]:
            target.parent.mkdir(parents=True,exist_ok=True)
            with target.open('xb') as stream:stream.write(data)
    installed=sorted(str(p.relative_to(work)) for p in work.rglob('*.olean'))
    expected=sorted(m.replace('.','/')+'.olean' for m in MODULES)
    if installed!=expected:raise RuntimeError('Unexpected project dependency object installed')
    (out/'dependency-bindings.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    return report
