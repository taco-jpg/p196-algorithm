#!/usr/bin/env python3
"""Recover reproduction files from the proposal plus an exact accepted-source cache.

No binary, network, proof tool, shell command, or source repair is used. The
caller supplies only the57 old .lean bodies from the already existing Root
bundle or a checkout of the canonical accepted-work directory.
"""
import argparse
import hashlib
import json
from pathlib import Path


def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}


def write(root,name,raw):
    path=root/name
    if path.is_absolute() and not path.is_relative_to(root): raise ValueError('Path escapes reproduction root')
    if '..' in Path(name).parts or Path(name).is_absolute(): raise ValueError('Unsafe reproduction path')
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(raw)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--proposal',type=Path,required=True)
    parser.add_argument('--reproduction',type=Path,required=True)
    parser.add_argument('--old-source-cache',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args()
    proposal_raw=args.proposal.read_bytes(); proposal=json.loads(proposal_raw)
    repro=json.loads(args.reproduction.read_bytes())
    if pin(proposal_raw)!=repro['proposal']:raise ValueError('Exact proposal differs')
    root=args.output.absolute()
    if root.exists():raise ValueError('Fresh reproduction directory required')
    root.mkdir(parents=True)
    inputs=root/'inputs';inputs.mkdir()
    source_bodies={}
    for name,row in proposal['files'].items():
        raw=row['content'].encode()
        if pin(raw)!={key:row[key] for key in ['bytes','sha256','git_blob']}:raise ValueError('Inline body differs')
        source_bodies[name]=raw
        if name.startswith('targets/'):write(inputs,name,raw)
        elif name.startswith('provenance/'):write(inputs,name[len('provenance/'):],raw)
    origin=json.loads((inputs/'BUNDLE_ORIGIN.json').read_bytes())
    for name in ['successor_gate.py','consumer_runtime_hydrate.py','lean_source.py']:
        write(inputs,'helpers/'+name,source_bodies[name])
    write(inputs,'helpers/physical_four_gate.py',source_bodies['history/physical_four_gate.py'])
    for name,row in repro['extra_original_inputs'].items():
        raw=row['content'].encode()
        if pin(raw)!=row['pin']:raise ValueError('Supplemental original input differs')
        write(inputs,name,raw)
    old=json.loads((inputs/'ACCEPTED_OLD57_INPUTS.json').read_bytes())
    for module in old['old_order']:
        rel=module.replace('.','/')
        alternatives=[args.old_source_cache/(rel+'.lean.txt'),args.old_source_cache/(rel+'.lean')]
        candidate=next((path for path in alternatives if path.is_file()),None)
        if candidate is None:raise ValueError('Missing accepted source cache: '+module)
        raw=candidate.read_bytes();expected={key:old['modules'][module]['source'][key] for key in ['bytes','sha256','git_blob']}
        if pin(raw)!=expected:raise ValueError('Accepted source cache differs: '+module)
        write(inputs,'old-sources/'+rel+'.lean.txt',raw)
    for name,expected in origin['files'].items():
        if pin((inputs/name).read_bytes())!=expected:raise ValueError('Original128 reconstruction differs: '+name)
    for name,row in repro['programs'].items():
        raw=row['content'].encode()
        if pin(raw)!=row['pin']:raise ValueError('Reproduction program differs')
        write(root,name,raw)
    for name in ['frozen_input_binding.py','prepare_actual_paired.py','actual_paired_gate.py','archive_inventory.py','save_job_outcomes.py','workflow.template.yml']:
        write(root,'src/'+name,source_bodies[name])
    for name,row in repro['reports'].items():
        raw=row['content'].encode()
        if pin(raw)!=row['pin']:raise ValueError('Reproduction report differs')
        write(root,name,raw)
    print(json.dumps({'status':'EXACT129_INPUTS_AND_PROGRAMS_RECONSTRUCTED','output':str(root),
                      'old_source_bodies':57,'old_binary_or_trace_bodies':0,'native_processes':0},sort_keys=True))


if __name__=='__main__':main()
