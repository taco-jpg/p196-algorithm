#!/usr/bin/env python3
"""Single-action exact transports from explicitly supplied external APIs."""
from pathlib import Path
import argparse
import json
import generate_sources as gen
import generate_transports as transport
import generate_split_transports as split
ROOT,MODROOT=gen.ROOT,gen.MODROOT

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--api',type=Path,default=ROOT/'reviews/external_representatives_ready.json')
    parser.add_argument('--api-sha256',default='980c9d7ea33cf4782f798170122f013ba7ed2a2d19e15f26ed470cc4f2a29f56')
    parser.add_argument('--output',default='data/generation_external19600_19665.json')
    args=parser.parse_args()
    raw=args.api.read_bytes()
    assert gen.sha(raw)==args.api_sha256
    dependencies=json.loads(raw)['dependencies']
    api={entry['saved_id']:entry for entry in dependencies}
    assert set(api)<=set(gen.EXTERNAL)
    audit,steps,rep_of,mappings=gen.load_inputs()
    modules=[]
    for sid in steps:
        rid=rep_of[sid]
        if rid not in api:
            continue
        entry=api[rid]
        for key in ['module','local_formula','unsat_endpoint','lean_path','source_sha256']:
            assert key in entry
        assert gen.sha(Path(entry['lean_path']).read_bytes())==entry['source_sha256']
        lines,record=transport.body(steps[sid],rid,mappings[sid],entry)
        modules.append(split.emit_module(sid,lines,record,[entry['module'],'Std.Sat.CNF.Relabel'],'External'))
    report={'schema':'p196-saved-rup-external-individual-transports-v1','status':'GENERATED_UNCOMPILED',
            'generator_sha256':gen.sha(Path(__file__).read_bytes()),'api_sha256':gen.sha(raw),
            'independent_audit_sha256':gen.AUDIT_HASH,'input_sha256':audit['input_sha256'],
            'dependencies':dependencies,'modules':modules,
            'summary':{'actions':len(modules),'modules':len(modules),'endpoints':sum(len(m['endpoints']) for m in modules)},
            'scope':'Exact local saved implications; original proof authors retain attribution.'}
    gen.save(ROOT/args.output,report)
    print(json.dumps(report['summary'],indent=2))
if __name__=='__main__':
    main()
