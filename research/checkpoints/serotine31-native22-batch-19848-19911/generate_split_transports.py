#!/usr/bin/env python3
"""Split unchecked transports into individual exact-source modules.

The grouped attempt remains unchanged. No Lean or solver is invoked.
"""
import json
from pathlib import Path
import generate_sources as gen
import generate_transports as transport

ROOT, PREFIX, MODROOT = gen.ROOT, gen.PREFIX, gen.MODROOT

def preserve_grouped():
    p=ROOT/'data/generation_internal.json'
    raw=p.read_bytes()
    prior=json.loads(raw)
    gen.put(ROOT/'history/grouped_aliases/generation_internal.json',raw)
    preserved=[]
    for module in prior['modules']:
        if module['kind']!='transport':
            continue
        p=ROOT/module['path']
        assert gen.sha(p.read_bytes())==module['source_sha256']
        gen.put(ROOT/'history/grouped_aliases'/module['path'],p.read_bytes())
        preserved.append({'module':module['module'],'path':module['path'],
                          'source_sha256':module['source_sha256'],
                          'status':'SUPERSEDED_UNACCEPTED_GROUPED_ATTEMPT'})
    gen.save(ROOT/'history/grouped_aliases/preservation.json',{
        'reason':'Original first grouped compile ended signal -9 without object; only unchecked aliases split.',
        'original_manifest_sha256':gen.sha(raw),'preserved':preserved,
        'failure_receipts':'Original verifier-owned logs remain unchanged; no result reclassified.'})

def emit_module(sid,lines,rec,imports,kind):
    name=f'SavedRup{kind}Transport{sid}'
    module=MODROOT+'.'+name
    output=[*(f'import {m}' for m in imports),'',
            '/-! Exact single saved local implication. The original hint formula',
            'is preserved literally. Global hint entailment remains separate. -/','']+lines
    raw='\n'.join(output).encode()
    path='lean/'+module.replace('.','/')+'.lean'
    gen.put(ROOT/path,raw)
    return {'module':module,'path':path,'source_sha256':gen.sha(raw),'source_bytes':len(raw),
            'kind':'transport','saved_actions':[sid],
            'representative_saved_ids':[rec['representative_saved_id']],
            'endpoints':rec['endpoints'],'imports':imports,'steps':[rec],
            'status':'GENERATED_UNCOMPILED'}

def main():
    preserve_grouped()
    audit,steps,rep_of,mappings=gen.load_inputs()
    modules=[]
    for sid in steps:
        rid=rep_of[sid]
        if rid not in gen.REPS or sid==rid:
            continue
        ns=PREFIX+f'.SavedStep{rid}Direct'
        api={'module':MODROOT+f'.SavedRupDirect{rid}',
             'local_formula':ns+'.localFormula','unsat_endpoint':ns+'.saved_local_unsat'}
        lines,rec=transport.body(steps[sid],rid,mappings[sid],api)
        modules.append(emit_module(sid,lines,rec,[api['module'],'Std.Sat.CNF.Relabel'],'Internal'))
    direct=json.loads((ROOT/'data/generation_direct.json').read_text())
    all_modules=direct['modules']+modules
    report={'schema':'p196-saved-rup-individual-transport-generation-v1','status':'GENERATED_UNCOMPILED',
            'generator_sha256':gen.sha(Path(__file__).read_bytes()),
            'transport_emitter_sha256':gen.sha((ROOT/'generate_transports.py').read_bytes()),
            'direct_manifest_sha256':gen.sha((ROOT/'data/generation_direct.json').read_bytes()),
            'independent_audit_sha256':gen.AUDIT_HASH,'input_sha256':audit['input_sha256'],
            'modules':all_modules,'scope':'42 local implications. Accepted8 direct sources unchanged; only34 unchecked aliases split.',
            'summary':{'direct_modules':8,'individual_transport_modules':len(modules),
                       'actions':42,'endpoints':sum(len(m['endpoints']) for m in all_modules)}}
    gen.save(ROOT/'data/generation_internal_split.json',report)
    print(json.dumps(report['summary'],indent=2))

if __name__=='__main__':
    main()
