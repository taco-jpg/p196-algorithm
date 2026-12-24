#!/usr/bin/env python3
"""Exact saved native22 local proofs; no compiler or solver invocation.

Reuses researcher21's immutable direct emitter and explicit CNF.relabel style.
The independent input audit reconstructs the original live LRAT database.
"""
from pathlib import Path
import hashlib
import json
import donor_direct as direct

ROOT = Path(__file__).resolve().parent
FIRST, LAST = 19848, 19911
MODROOT = 'P196.FoldedDFAMonitor.Native22Refutation'
PREFIX = direct.PREFIX
REPS = [19853,19857,19863,19864,19869,19871,19873,19893]
EXTERNAL = [19463,19515,19600,19665]
AUDIT_HASH = '70029590782428587e8cc032d26ba61a34af0a728369be8e1281407b82fb8775'
direct.FIRST, direct.LAST = FIRST, LAST

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == raw, 'Refusing changed-file overwrite: '+str(path)
    else:
        path.write_bytes(raw)

def save(path, obj):
    put(path, (json.dumps(obj,indent=2)+'\n').encode())

def load_inputs():
    raw=(ROOT/'reviews/independent_input_shape_audit.json').read_bytes()
    assert sha(raw)==AUDIT_HASH
    audit=json.loads(raw)
    assert audit['selection']==[FIRST,LAST]
    for name,digest in audit['input_sha256'].items():
        path=Path('/workspace/scratch/4afafa01ec65/rup19592_19719/data')/name
        assert sha(path.read_bytes())==digest
    steps={}
    for row in audit['target_rows']:
        sid=row['saved_id']
        assert sid not in steps
        step=dict(row)
        hints={}
        for hid,c in zip(row['saved_hints'],row['hint_clauses']):
            assert hid not in hints or hints[hid]==c
            hints[hid]=c
        step['unique_hint_clauses']=[{'id':h,'clause':c} for h,c in hints.items()]
        steps[sid]=step
    assert list(steps)==list(range(FIRST,LAST+1))
    rep_of={}
    for group in audit['groups']:
        for sid in group['members']:
            rep_of[sid]=group['selected_representative']
    assert sorted(set(rep_of.values())-set(EXTERNAL))==REPS
    mappings={r['saved_id']:r['renaming_one_based'] for r in audit['renamings']}
    return audit,steps,rep_of,mappings

def direct_modules(steps, input_hash):
    modules=[]
    for sid in REPS:
        raw,rec=direct.emit(steps[sid],input_hash)
        put(ROOT/rec['source_path'],raw)
        modules.append({'module':rec['module'],'path':rec['source_path'],
                        'source_sha256':sha(raw),'source_bytes':len(raw),'kind':'direct',
                        'saved_actions':[sid],'representative_saved_ids':[sid],
                        'endpoints':rec['endpoints'],'steps':[rec],
                        'imports':[MODROOT+'.RupComposition'],'status':'GENERATED_UNCOMPILED'})
    return modules

def main():
    audit,steps,rep_of,mappings=load_inputs()
    packet={'schema':'p196-exact-saved-rup-batch-v1','range':[FIRST,LAST],
            'input_sha256':audit['input_sha256'],'independent_audit_sha256':AUDIT_HASH,
            'samples':list(steps.values()),'status':'EXTRACTED_UNCOMPILED'}
    save(ROOT/'data/saved_batch.json',packet)
    modules=direct_modules(steps,sha((ROOT/'data/saved_batch.json').read_bytes()))
    report={'schema':'p196-saved-rup-eight-new-representatives-v1','status':'GENERATED_UNCOMPILED',
            'generator_sha256':sha(Path(__file__).read_bytes()),
            'donor_sha256':sha((ROOT/'donor_direct.py').read_bytes()),
            'independent_audit_sha256':AUDIT_HASH,'input_sha256':audit['input_sha256'],
            'modules':modules,'scope':'Eight exact local representative implications; global hint entailment is separate.'}
    save(ROOT/'data/generation_direct.json',report)
    print(json.dumps({'direct_modules':len(modules),'source_bytes':sum(m['source_bytes'] for m in modules),
                      'manifest':str(ROOT/'data/generation_direct.json')},indent=2))

if __name__=='__main__':
    main()
