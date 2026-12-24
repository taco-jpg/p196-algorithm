#!/usr/bin/env python3
"""Verify the frozen six-endpoint Extremal module; reuse three accepted imports."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
MODULE = 'P196.Direct196Nongrowth.OuterOneExtremal'
SCALAR = 'P196.Direct196Nongrowth.OuterOneSupportScalar'
PREFIX = 'P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction'
FOUNDATION = 'P196.Foundations.LychrelDigitSums'
BRANCH = 'research/serotine91-outer-one-extremal-verify-20261224'


def digest(path):
    with Path(path).open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def expected_audit(control):
    header = 'import '+MODULE+'\nopen '+MODULE+'\n'
    header += 'open P196.Direct196Nongrowth.OuterOneSupport\n'
    header += 'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n'
    header += 'set_option autoImplicit false\n\n'
    return header+'\n'.join(control['type_examples'])+'\n'+''.join(
        '#print axioms '+name+'\n' for name in control['endpoints'])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--packet', type=Path, required=True)
    p.add_argument('--expected-control', required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--prepare-only', action='store_true')
    args = p.parse_args()
    packet = args.packet.resolve()
    if digest(packet/'control.json') != args.expected_control:
        raise ValueError('Control hash mismatch')
    control = json.loads((packet/'control.json').read_text())
    actual = {f.relative_to(packet).as_posix() for f in packet.rglob('*') if f.is_file()}
    if actual != set(control['files']) | {'control.json'}:
        raise ValueError('Packet member set mismatch')
    for rel, pin in control['files'].items():
        f = packet/rel
        if f.is_symlink() or not f.resolve().is_relative_to(packet):
            raise ValueError('Unsafe packet path')
        if f.stat().st_size != pin['bytes'] or digest(f) != pin['sha256']:
            raise ValueError('Packet identity mismatch: '+rel)
    if digest(__file__) != control['files']['extremal_gate.py']['sha256']:
        raise ValueError('Driver identity mismatch')
    h = load('r91_existing_stage_helper', packet/'successor_gate.py')
    policy = load('r91_canonical_policy', packet/'lean_source.py')
    name = control['module']
    h.require(name == MODULE and control['imports'] == [SCALAR, PREFIX], 'Exact target/import scope differs')
    h.require(set(control['dependencies']) == {SCALAR, PREFIX, FOUNDATION}, 'Exactly three dependencies required')
    h.require(control['dependency_compilations'] == control['dependency_replays'] == 0
              and control['dependency_replay_only'] == [], 'No dependency native execution')
    h.require(control['dependencies'][SCALAR]['status'] == 'ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT',
              'Scalar acceptance is pending')
    relsource = Path('work') / (name.replace('.', '/')+'.lean')
    source_raw = (packet/relsource).read_bytes()
    h.require(digest(packet/relsource) == control['source_sha256'], 'Frozen target source identity mismatch')
    h.validate_source(source_raw, policy, control['imports'])
    audit_raw = (packet/'ImportedAudit.lean.txt').read_bytes()
    audit_pin = control['imported_audit']
    h.require(audit_pin['path'] == 'ImportedAudit.lean.txt'
              and audit_pin['full_type_examples'] == 6
              and audit_pin['axiom_endpoints'] == control['endpoints'], 'Full-type audit scope mismatch')
    h.require(len(audit_raw) == audit_pin['bytes']
              and digest(packet/'ImportedAudit.lean.txt') == audit_pin['sha256'], 'Frozen imported audit mismatch')
    h.validate_source(audit_raw, policy, [name])
    h.require(len(control['type_examples']) == 6 and audit_raw.decode() == expected_audit(control),
              'Exact six intended full types differ')
    h.require(sum(line.startswith('example :') for line in policy.strip(audit_raw.decode()).splitlines()) == 6,
              'Six literal full-type examples required')
    h.require(len(control['endpoints']) == len(set(control['endpoints'])) == 6, 'Six exact endpoints required')
    sources = {name:source_raw}
    for dep, pin in control['dependencies'].items():
        rel = Path('work')/(dep.replace('.', '/')+'.lean')
        h.require(digest(packet/rel) == pin['source_sha256'], 'Dependency source mismatch')
        h.require(digest((packet/rel).with_suffix('.olean')) == pin['object_sha256'], 'Dependency object mismatch')
        sources[dep] = (packet/rel).read_bytes()
    todo, closure = [name], set()
    while todo:
        current = todo.pop()
        if current in closure:
            continue
        h.require(current in sources, 'Missing import '+current)
        closure.add(current)
        todo.extend(m for m in policy.imports(sources[current].decode()) if m.startswith('P196.'))
    h.require(closure == set(sources) and len(closure) == 4, 'Exact target/three-dependency closure differs')
    output = args.output.absolute()
    h.require(not output.exists(), 'Each attempt needs fresh output')
    output.mkdir(parents=True, mode=0o700)
    args.output = output
    records = []
    try:
        work = output/'work'
        snapshots = {str(packet/'control.json'):args.expected_control}
        for rel, pin in control['files'].items():
            src = packet/rel
            snapshots[str(src)] = pin['sha256']
            if rel.startswith('work/'):
                dest = output/rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                if dest.suffix in {'.olean','.trace'}:
                    try:
                        os.link(src,dest)
                    except OSError:
                        shutil.copyfile(src,dest)
                else:
                    shutil.copyfile(src,dest)
                snapshots[str(dest)] = pin['sha256']
        source = output/relsource
        obj = source.with_suffix('.olean')
        audit = output/'ImportedAudit.lean'
        audit.write_bytes(audit_raw)
        snapshots[str(audit)] = digest(audit)
        h.require(not obj.exists(), 'New target object must be absent')
        reuse = {'dependencies':control['dependencies'], 'dependency_compilations':0,
                 'dependency_replay_only':control['dependency_replay_only'],
                 'dependency_replay_reason':control['dependency_replay_reason']}
        h.save(output/'evidence/dependency-reuse.json',reuse)
        h.save(output/'evidence/control.json',control)
        snapshots[str(output/'evidence/dependency-reuse.json')] = digest(output/'evidence/dependency-reuse.json')
        if args.prepare_only:
            result = {'status':'PREPARED_ONLY','module':name,'source_sha256':digest(source),'native_processes':0}
        else:
            h.require(os.environ.get('GITHUB_ACTIONS') == 'true'
                      and os.environ.get('GITHUB_REF_NAME') == BRANCH,
                      'Only the assigned isolated hosted branch may execute')
            rt = Path('/workspace/scratch/ffba608bf883/native_runtime')
            args.compiler = rt/'runtime/toolchain/bin/lean'
            args.checker = rt/'runtime/checker/.lake/build/bin/lean4checker'
            args.runtime_receipt = rt/'export_evidence/export_receipt.json'
            h.validate_runtime(args,control)
            compiler, checker = str(args.compiler), str(args.checker)
            env = dict(os.environ, PATH=str(args.compiler.parent)+os.pathsep+os.environ.get('PATH',''),
                       LEAN_PATH=str(work),LEAN_NUM_THREADS='1')
            os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
            dependency_records = []
            for dep in control['dependency_replay_only']:
                ds = work/(dep.replace('.','/')+'.lean')
                do = ds.with_suffix('.olean')
                dependency_records.append(h.run_stage('dependency_replay_'+dep.split('.')[-1],
                    [checker,'-v',dep],work,args,env,ds,do,audit,snapshots))
            records.append(h.run_stage('compile',[compiler,'-DwarningAsError=true','-j1','-o',str(obj),str(source)],
                                  work,args,env,source,obj,audit,snapshots))
            h.require(obj.is_file(), 'Compilation produced no object')
            objhash = digest(obj)
            snapshots[str(obj)] = objhash
            records.append(h.run_stage('replay',[checker,'-v',name],work,args,env,source,obj,audit,snapshots))
            records.append(h.run_stage('audit',[compiler,'-DwarningAsError=true','-j1',str(audit)],
                                       work,args,env,source,obj,audit,snapshots))
            axioms = h.parse_axioms((output/'evidence/audit.log').read_text(),control['endpoints'])
            h.require(digest(obj) == objhash, 'Target object changed between proof stages')
            h.check_snapshots(snapshots)
            h.validate_runtime(args,control)
            h.require(h.NATIVE_PROCESSES == 3 and dependency_records == [], 'Exactly three target stages required')
            result = {'status':'STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS',
                      'module':name,'source_sha256':digest(source),'object_sha256':objhash,
                      'control_sha256':args.expected_control,'driver_sha256':digest(__file__),
                      'source_commit':os.environ.get('GITHUB_SHA'),'workflow_run':os.environ.get('GITHUB_RUN_ID'),
                      'records':records,'dependency_replay_records':dependency_records,
                      'endpoints':control['endpoints'],'axioms':axioms,'native_processes':h.NATIVE_PROCESSES,
                      'imported_audit_sha256':digest(audit),'full_type_examples':6,
                      'explicit_type_examples':control['type_examples'],
                      'dependency_compilations':0,'dependency_replays':0,
                      'object_bytes':obj.stat().st_size,
                      'scope':'One actual-predecessor Extremal module/six endpoints; no first-hit, occurrence, or P196 verdict'}
        h.save(output/'result.json',result)
        print(json.dumps({k:v for k,v in result.items() if k in ['status','source_sha256','object_sha256','native_processes']}))
        return 0
    except Exception as error:
        h.save(output/'result.json',{'status':'FAILED','module':name,'error':repr(error),
                                   'completed_records':records,'native_processes':h.NATIVE_PROCESSES,
                                   'source_commit':os.environ.get('GITHUB_SHA'),
                                   'workflow_run':os.environ.get('GITHUB_RUN_ID'),
                                   'scope':'No new target proof acceptance; prior import acceptance unchanged'})
        raise


if __name__ == '__main__':
    sys.exit(main())
