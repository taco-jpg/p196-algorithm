#!/usr/bin/env python3
"""Data-only hydration of the exact already accepted runtime artifact in CI.

This never downloads, builds, probes, or executes Lean/checker binaries. The
caller downloads the pinned artifact; only its exact manifest-bound bytes are
restored into a fresh, hosted-runner-only destination.
"""
from pathlib import Path, PurePosixPath
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
import resource
import shutil
import tarfile
import zipfile

ARTIFACT_ID = 17786433755
RUN_ID = 51633588102
ARTIFACT_BYTES = 563141676
ARTIFACT_SHA = '5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8'
BUNDLE_BYTES = 561113965
BUNDLE_SHA = '0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80'
MANIFEST_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RECEIPT_SHA = '76a4a340850940a6bd4ef6577dbeb1638fa9bcdf0a860d86e433cdbd905fb0be'
LEAN_SHA = '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA = '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
CHECKER_COMMIT = 'e11f65c651edd58d68ba260015d2bfde5102cd7f'
DESTINATION = Path('/workspace/scratch/ffba608bf883/native_runtime')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def relative(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.parts and all(x not in {'..','.'} for x in path.parts)
            and '\\' not in name and path.as_posix() == name, 'Unsafe archive path: ' + name)
    return path


def ordinary_parents(path):
    require(not any(p.is_symlink() for p in [path, *path.parents]), 'Symlink in output path: ' + str(path))


def validate_manifest(raw):
    require(sha(raw) == MANIFEST_SHA, 'Exact runtime manifest hash differs')
    manifest = json.loads(raw)
    require(manifest['checker_commit'] == CHECKER_COMMIT and manifest['lean_sha256'] == LEAN_SHA
            and manifest['checker_sha256'] == CHECKER_SHA and manifest['toolchain'] == 'leanprover/lean4:v4.19.0'
            and manifest['p196_compilations'] == manifest['p196_replays'] == 0, 'Exact runtime provenance differs')
    rows = {row['path']: row for row in manifest['files']}
    require(len(rows) == len(manifest['files']) == 5145, 'Runtime member set differs')
    for name, row in rows.items():
        path = relative(name)
        require(path.parts[0] == 'runtime' and 'P196' not in path.parts, 'Unexpected project/runtime member')
        require(row['type'] in {'file','directory','symlink'}, 'Unsupported runtime member type')
        if row['type'] == 'symlink':
            target = PurePosixPath(row['target'])
            require(not target.is_absolute(), 'Absolute runtime symlink rejected')
            resolved = PurePosixPath(os.path.normpath(str(path.parent/target)))
            require(resolved.parts and resolved.parts[0] == 'runtime' and '..' not in resolved.parts,
                    'Runtime symlink escapes the restored tree')
        else:
            require(row['mode'] & ~0o777 == 0, 'Special permission bits rejected')
    require(sum(row['type'] == 'file' for row in rows.values()) == 4672, 'Runtime regular-file count differs')
    require(sum(row.get('bytes',0) for row in rows.values()) == 1832847521, 'Runtime total regular bytes differs')
    return manifest, rows


def stream_file(source, target, size, expected):
    ordinary_parents(target); target.parent.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(); count = 0
    with target.open('xb') as output:
        for block in iter(lambda: source.read(1024*1024), b''):
            count += len(block); require(count <= size, 'Archive member exceeds pinned size')
            output.write(block); digest.update(block)
    require(count == size and digest.hexdigest() == expected, 'Restored bytes do not match exact pin: ' + str(target))


def hydrate(args):
    require(os.environ.get('GITHUB_ACTIONS') == 'true', 'Runtime restoration is restricted to the fresh hosted workflow')
    require(args.destination == DESTINATION, 'The unchanged controller requires the exact runtime destination')
    ordinary_parents(args.destination)
    require(not args.destination.exists(), 'Existing runtime is never overwritten by this hydrator')
    require(args.artifact_zip.is_file() and not args.artifact_zip.is_symlink(), 'Pinned downloaded artifact is absent')
    require(args.artifact_zip.stat().st_size == ARTIFACT_BYTES and file_sha(args.artifact_zip) == ARTIFACT_SHA,
            'Exact original GitHub artifact identity differs')
    require(shutil.disk_usage(args.artifact_zip.parent).free >= 3*1024**3, 'Insufficient space for exact runtime restoration')
    args.destination.mkdir(parents=True, mode=0o700)
    evidence = args.destination/'export_evidence'; evidence.mkdir()
    bundle = args.destination/'runtime.tar.gz'
    with zipfile.ZipFile(args.artifact_zip) as archive:
        names = [x.filename for x in archive.infolist()]
        for name in ['runtime.tar.gz','runtime_manifest.json','export_receipt.json','job_outcomes.json']:
            require(names.count(name) == 1, 'Required artifact member absent or duplicated: ' + name)
        manifest_raw = archive.read('runtime_manifest.json'); manifest, rows = validate_manifest(manifest_raw)
        receipt_raw = archive.read('export_receipt.json'); require(sha(receipt_raw) == RECEIPT_SHA, 'Original tool export receipt differs')
        receipt = json.loads(receipt_raw)
        require(receipt['status'] == 'PASS_TOOL_EXPORT' and receipt['bundle_sha256'] == BUNDLE_SHA
                and receipt['bundle_bytes'] == BUNDLE_BYTES and receipt['manifest_sha256'] == MANIFEST_SHA,
                'Original exported bundle binding differs')
        outcome_raw = archive.read('job_outcomes.json'); outcome = json.loads(outcome_raw)
        require(outcome['run_id'] == str(RUN_ID) and outcome['commit'] == 'f4f212529c90473e67ab365a992af37a9d9d5df9'
                and outcome['outcomes']['PACKAGE_OUTCOME'] == 'success', 'Original runtime workflow provenance differs')
        for name, raw in [('runtime_manifest.json',manifest_raw),('export_receipt.json',receipt_raw),('job_outcomes.json',outcome_raw)]:
            (evidence/name).write_bytes(raw)
        info = archive.getinfo('runtime.tar.gz'); require(info.file_size == BUNDLE_BYTES, 'Bundle member length differs')
        with archive.open(info) as source:
            stream_file(source,bundle,BUNDLE_BYTES,BUNDLE_SHA)
    seen = set(); symlinks = []
    with tarfile.open(bundle,'r|gz') as archive:
        for member in archive:
            require(member.name in rows and member.name not in seen, 'Unlisted or duplicate runtime member')
            seen.add(member.name); row = rows[member.name]; target = args.destination/member.name
            ordinary_parents(target)
            if row['type'] == 'file':
                require(member.isfile() and member.size == row['bytes'] and member.mode == row['mode'], 'Runtime file type/size/mode differs')
                source = archive.extractfile(member); require(source is not None, 'Runtime file data absent')
                with source:
                    stream_file(source,target,row['bytes'],row['sha256'])
                target.chmod(row['mode'])
            elif row['type'] == 'directory':
                require(member.isdir() and member.mode == row['mode'], 'Runtime directory differs')
                target.mkdir(parents=True,exist_ok=True); target.chmod(row['mode'])
            else:
                require(member.issym() and member.linkname == row['target'], 'Runtime symbolic-link binding differs')
                symlinks.append((target,row['target']))
    require(seen == set(rows), 'Runtime bundle incomplete')
    for target, link in symlinks:
        ordinary_parents(target); target.parent.mkdir(parents=True,exist_ok=True); target.symlink_to(link)
    for name,row in rows.items():
        target=args.destination/name
        if row['type']=='file':
            ordinary_parents(target)
            require(target.stat().st_size == row['bytes'] and file_sha(target)==row['sha256'], 'Restored regular-file readback failed')
        elif row['type']=='symlink':
            require(target.is_symlink() and os.readlink(target)==row['target']
                    and target.resolve(strict=True).is_relative_to(args.destination), 'Restored internal symlink differs')
        else:
            require(target.is_dir() and not target.is_symlink(), 'Restored directory differs')
    require(file_sha(args.destination/manifest['lean_path'])==LEAN_SHA
            and file_sha(args.destination/manifest['checker_path'])==CHECKER_SHA, 'Exact compiler/checker binary readback differs')
    result={'status':'EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH','artifact_id':ARTIFACT_ID,'workflow_run':RUN_ID,
        'artifact_sha256':ARTIFACT_SHA,'bundle_sha256':BUNDLE_SHA,'manifest_sha256':MANIFEST_SHA,
        'export_receipt_sha256':RECEIPT_SHA,'destination':str(args.destination),'records_verified':len(rows),
        'regular_files_verified':4672,'source_workflow_outcomes':outcome,
        'source_workflow_catalogue_failure_preserved':outcome['outcomes']['CATALOG_OUTCOME']=='failure',
        'native_processes_launched':0,'runtime_builds':0,'p196_compilations':0,'p196_replays':0,
        'proof_acceptance_credit':0,'completed_utc':datetime.now(timezone.utc).isoformat()}
    args.receipt.parent.mkdir(parents=True,exist_ok=True); ordinary_parents(args.receipt)
    require(not args.receipt.exists(),'Hydration receipt already exists')
    args.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifact-zip',type=Path)
    parser.add_argument('--destination',type=Path,default=DESTINATION)
    parser.add_argument('--receipt',type=Path)
    parser.add_argument('--inspect-manifest',type=Path)
    args=parser.parse_args()
    if args.inspect_manifest:
        manifest,rows=validate_manifest(args.inspect_manifest.read_bytes())
        print(json.dumps({'status':'EXACT_MANIFEST_STRUCTURE_CHECKED_ONLY','members':len(rows),
                          'native_processes_launched':0,'files_restored':0}))
        return
    require(args.artifact_zip is not None and args.receipt is not None,'Artifact and new receipt paths required')
    resource.setrlimit(resource.RLIMIT_AS,(1024**3,1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
    hydrate(args)


if __name__ == '__main__':
    main()
