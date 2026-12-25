from pathlib import Path
import hashlib
import json

BASE = Path('/workspace/scratch/ab208c869d0b/research_cache')

def pin(data):
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(f'blob {len(data)}\0'.encode()+data).hexdigest()}

def endpoint_declarations(source):
    import re
    result = {}
    for match in re.finditer(r'^theorem ([A-Za-z0-9_]+)', source, re.M):
        stop = source.index(':= by', match.start())
        result[match.group(1)] = source[match.start():stop]
    return result

old_adapter = '      rw [hr 0 (by omega),hphysical.1] at houter\n      omega'
new_adapter = ('      rw [hr 0 (by omega)] at houter\n'
               '      have hr0 : r 0 = 9 := hphysical.1\n'
               '      omega')

for folder, name in [
    ('q16_nine_tail', 'Q1127161716NineTailCut'),
    ('q15_seventh', 'Q1127161715SeventhRestriction'),
]:
    srcdir = BASE/folder
    out = srcdir/'revisions'/'r1'
    out.mkdir(parents=True, exist_ok=True)
    original = (srcdir/(name+'.lean.txt')).read_bytes()
    source = original.decode()
    assert source.count(old_adapter) == 1
    revised = source.replace(old_adapter, new_adapter)
    edits = ['Resolve the local definitional alias r through a typed equality before omega; preserve the exact intended endpoint.']
    old = '(hv : v ≤ 18) (ha : a ≤ 18) (hb : b ≤ 18)'
    new = '(hv : v ≤ 18) (_ha : a ≤ 18) (hb : b ≤ 18)'
    assert revised.count(old) == 1
    revised = revised.replace(old,new)
    edits.insert(0, 'Retain the redundant private scalar bound a <= 18 but name its binder _ha; Q16 original diagnostics identify this linter failure, while Q15 derives the stronger a <= 15 from its q equations.')
    assert endpoint_declarations(source) == endpoint_declarations(revised)
    (out/(name+'.lean.txt')).write_text(revised)
    for filename in ['ImportedAudit.lean.txt','ENDPOINTS.json']:
        (out/filename).write_bytes((srcdir/filename).read_bytes())
    metadata = {
        'status':'SOURCE_REPAIR_PENDING_INDEPENDENT_REVIEW_AND_ORIGINAL_NATIVE_RUN',
        'source_author':'root', 'module': 'P196.Direct196Nongrowth.'+name,
        'original_source':pin(original), 'revised_source':pin(revised.encode()),
        'audit':pin((out/'ImportedAudit.lean.txt').read_bytes()),
        'endpoint_metadata':pin((out/'ENDPOINTS.json').read_bytes()),
        'public_declarations_byte_equal':True, 'audit_bytes_equal':True,
        'endpoint_metadata_bytes_equal':True, 'options_unchanged':True,
        'native_execution':False, 'changes':edits,
        'diagnostic_provenance':{
            'candidate':'7f6c4beaa49b6efd734cbaac3c7901a2fc95580c',
            'original_carrier':'6c140dab008fc281c1af3238b269a6bca172ecf5',
            'run_id':51828062733, 'job_id':160230201106,
            'source_errors':['75:19 unused variable ha','646:26 rewrite fails through the local alias r'],
            'q15_scope':'Prevent the exact copied adapter failure before its first native execution.'
        }
    }
    (out/'REVISION.json').write_text(json.dumps(metadata,indent=2,ensure_ascii=False)+'\n')
    print(folder,json.dumps(metadata['revised_source']),json.dumps(metadata['audit']))
