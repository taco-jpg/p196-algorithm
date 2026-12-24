"""Install exactly nine accepted objects; preserve each original verification context."""
from pathlib import Path
import json,re,shutil,tarfile,zipfile
from accepted_inputs import inspect_root7,inspect_own
from nat12_dependency import inspect_nat12
from prior_reuse import digest_bytes

MODULES=['P196.K1MaskNormalization.'+n for n in
         ['Norm','Bounds','Word64','ClearBit','PairSum','PairSumWord64']]
MODULES+=['P196.K1WindowRetention.'+n for n in ['Scans','Step','Horizon']]


def read_pair(path,group,item):
    rel=item['module'].replace('.','/')
    source_member=item.get('source_member','sources/'+rel+'.lean.txt')
    if group=='root7':
        with tarfile.open(path,'r:gz') as archive:
            return archive.extractfile(source_member).read(),archive.extractfile(item['object_member']).read()
    with zipfile.ZipFile(path) as archive:
        return archive.read(source_member),archive.read(item['object_member'])


def inspect_dependencies(root7_path,own_path,nat12_path,config):
    specs=config['accepted_dependencies'];paths={'root7':root7_path,'own':own_path,'nat12':nat12_path}
    reports={'root7':inspect_root7(root7_path,specs['root7'],config['runtime']),
             'own':inspect_own(own_path,specs['own'],config['own_dependency_targets'],
                 config['runtime'],config['archives']['runtime'],config['own_dependency_policy']),
             'nat12':inspect_nat12(nat12_path,specs['nat12'],config)}
    selected=[]
    for group in ['root7','own','nat12']:
        selected.extend(dict(item,provider_group=group) for item in reports[group]['modules'])
    if [r['module'] for r in selected]!=MODULES:
        raise RuntimeError('Accepted dependency union differs from the exact nine modules')
    by_module={r['module']:r for r in selected}
    original_nat=reports['nat12']['original_dependencies']
    for module in original_nat['project_modules']:
        if (original_nat['sources'][module]!=by_module[module]['source_sha256']
            or original_nat['objects'][module]!=by_module[module]['object_sha256']):
            raise RuntimeError('Original Nat12 dependency differs from the accepted union: '+module)
    expected=config['expected_dependency_bindings']
    if [r['module'] for r in expected]!=MODULES:
        raise RuntimeError('Reviewed dependency inventory differs')
    for item,want in zip(selected,expected):
        source,obj=read_pair(paths[item['provider_group']],item['provider_group'],item)
        if (digest_bytes(source)!=item['source_sha256'] or digest_bytes(obj)!=item['object_sha256']
            or item['source_sha256']!=want['source_sha256'] or item['object_sha256']!=want['object_sha256']
            or len(source)!=want['source_bytes'] or len(obj)!=want['object_bytes']
            or re.findall(r'(?m)^import\s+([\w.]+)\s*$',source.decode())!=want['imports']):
            raise RuntimeError('Accepted dependency bytes or imports differ: '+item['module'])
    return {'status':'NINE_ORIGINAL_ACCEPTED_WORD_DEPENDENCIES_VALIDATED_NO_NATIVE',
            'modules':selected,'sources':{r['module']:r['source_sha256'] for r in selected},
            'objects':{r['module']:r['object_sha256'] for r in selected},
            'original_provenance':reports,'project_modules':MODULES,
            'dependency_compilations':0,'dependency_replays':0}


def load_dependencies(inputs,config,work,out):
    work,out=Path(work),Path(out);retained=out/'dependencies';retained.mkdir(exist_ok=False)
    paths={}
    for group in ['root7','own','nat12']:
        spec=config['accepted_dependencies'][group];provider=config['archives'][spec['archive']]
        expected=spec['archive_sha256'] if group=='root7' else spec['artifact_sha256']
        if provider['sha256']!=expected:raise RuntimeError('Accepted dependency provider hash differs')
        if group!='root7' and (provider['kind']!='artifact' or provider['format']!='zip'
            or provider['artifact_id']!=spec['artifact_id'] or provider['run_id']!=spec['run_id']
            or provider['source_commit']!=spec['carrier_commit']):
            raise RuntimeError('Accepted dependency artifact identity differs')
        target=retained/(group+('.tar.gz' if group=='root7' else '.zip'))
        shutil.copyfile(inputs.archive(spec['archive']),target);paths[group]=target
    report=inspect_dependencies(paths['root7'],paths['own'],paths['nat12'],config)
    for item in report['modules']:
        rel=Path(item['module'].replace('.','/'));group=item['provider_group']
        source,obj=read_pair(paths[group],group,item)
        if digest_bytes(source)!=item['source_sha256'] or digest_bytes(obj)!=item['object_sha256']:
            raise RuntimeError('Accepted dependency changed during installation')
        for target,data in [(work/rel.with_suffix('.lean'),source),(work/rel.with_suffix('.olean'),obj),
            (out/'sources'/rel.with_suffix('.lean.txt'),source),(out/'objects'/rel.with_suffix('.olean'),obj)]:
            target.parent.mkdir(parents=True,exist_ok=True)
            with target.open('xb') as stream:stream.write(data)
    installed=sorted(str(p.relative_to(work)) for p in work.rglob('*.olean'))
    if installed!=sorted(m.replace('.','/')+'.olean' for m in MODULES):
        raise RuntimeError('Unexpected project dependency object installed')
    (out/'dependency-bindings.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
    return report
