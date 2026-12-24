#!/usr/bin/env python3
"""Data-only reconstruction and fresh restoration of the pinned checkpoint ZIP."""
from pathlib import Path, PurePosixPath
import argparse, datetime, hashlib, json, shutil, stat, zipfile

TRANSPORT_SHA = '4366fac5c50c996b6fe01325baef761ad42df4c7711eed0f19487907cb3eecba'
ARCHIVE_SHA = '75e689f3912effbfd06e7bd20f7bd6cc7e3da0b3e7d30e7bc4fe542b1e9fd56f'
ARCHIVE_BYTES = 11173314
SOURCE_SHA = '5538ee9d7670c4f2fc85ec1f3c0f33b6162f26a1191e7fc6d089644cb7883edb'
PLAN_SHA = 'ccdc3c4273cc5db4ef67619eea2a1f50e5e7f809dcbc593970f448f2621f5fb0'
RESTORE_MANIFEST_SHA = '8f6ac871836ed181105d883fc031a440804caa1fd3c21d4e6b8a1c710d08d86e'
SOURCE_PATH = 'lean/P196/FoldedDFAMonitor/Native22Refutation/SavedRupRemaining19848_19909.lean'
PLAN_PATH = 'data/generation_remaining_combined.json'


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def file_sha(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source,'sha256').hexdigest()


def ordinary(path):
    require(not any(p.is_symlink() for p in [path,*path.parents]),'Symlink in filesystem path: '+str(path))


def regular(path):
    ordinary(path)
    require(path.is_file() and stat.S_ISREG(path.stat().st_mode),'Regular file required: '+str(path))


def relative(name):
    path = PurePosixPath(name)
    require(bool(name) and '\\' not in name and '\x00' not in name and not path.is_absolute()
            and path.parts and all(p not in ('.','..') for p in path.parts)
            and path.as_posix()==name,'Unsafe archive/transport path: '+repr(name))
    return Path(*path.parts)


def restore(args):
    manifest_path = args.packet/'transport_manifest.json'
    regular(manifest_path)
    manifest_raw = manifest_path.read_bytes()
    require(sha(manifest_raw)==TRANSPORT_SHA,'Transport manifest pin mismatch')
    manifest = json.loads(manifest_raw)
    require(manifest['archive_sha256']==ARCHIVE_SHA and manifest['archive_bytes']==ARCHIVE_BYTES,
            'Unexpected archive identity')
    require(manifest['source_sha256']==SOURCE_SHA and manifest['plan_sha256']==PLAN_SHA,
            'Unexpected mathematical source/plan pins')
    parts = manifest['parts']
    require(len(parts)==43 and [p['index'] for p in parts]==list(range(43)),'Wrong ordered part set')
    ordinary(args.archive); ordinary(args.bundle_root)
    require(not args.archive.exists() and not args.bundle_root.exists(),'Fresh archive and bundle paths required')
    require(not args.archive.is_relative_to(args.bundle_root),'Archive must be outside the extraction directory')
    args.archive.parent.mkdir(parents=True,exist_ok=True)
    part_receipts = []
    with args.archive.open('xb') as assembled:
        for index, row in enumerate(parts):
            require(row['path']==f'archive_parts/checkpoint.part{index:04d}','Unexpected part path')
            path = args.packet/relative(row['path'])
            regular(path); raw = path.read_bytes()
            blob_sha = hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\x00'+raw).hexdigest()
            require(len(raw)==row['bytes'] and sha(raw)==row['sha256']
                    and blob_sha==row['git_blob_sha1'],'Part identity mismatch: '+row['path'])
            assembled.write(raw)
            part_receipts.append({'path':row['path'],'bytes':len(raw),'sha256':sha(raw),'git_blob_sha1':blob_sha})
    require(args.archive.stat().st_size==ARCHIVE_BYTES and file_sha(args.archive)==ARCHIVE_SHA,
            'Assembled archive identity mismatch')
    with zipfile.ZipFile(args.archive) as archive:
        members = archive.infolist()
        require(len(members)==manifest['archive_members']==1096,'Archive member count differs')
        require(sum(m.file_size for m in members)==manifest['uncompressed_bytes']==51684914,
                'Archive uncompressed byte count differs')
        entries = {}
        for member in members:
            name = member.filename[:-1] if member.is_dir() else member.filename
            rel = relative(name)
            require(name not in entries,'Duplicate archive path: '+name)
            mode = member.external_attr >> 16
            kind = stat.S_IFMT(mode)
            require(not member.flag_bits & 1,'Encrypted ZIP member rejected')
            require(not stat.S_ISLNK(mode),'ZIP symbolic link rejected')
            require(kind in ((0,stat.S_IFDIR) if member.is_dir() else (0,stat.S_IFREG)),
                    'Non-regular ZIP member rejected: '+name)
            require(mode & 0o7000 == 0,'Special permission bits rejected')
            entries[name] = (member,rel,mode)
        for name, (_,rel,_) in entries.items():
            for parent in rel.parents:
                if parent.as_posix() in entries:
                    require(entries[parent.as_posix()][0].is_dir(),'File/parent archive path collision: '+name)
        require(SOURCE_PATH in entries and PLAN_PATH in entries and 'CHECKPOINT_INVENTORY.json' in entries,
                'Expected flat checkpoint layout')
        require(SOURCE_PATH[:-5]+'.olean' not in entries,'Pending target object unexpectedly present')
        args.bundle_root.mkdir(parents=True,mode=0o700)
        regular_count = 0
        for member, rel, mode in entries.values():
            target = args.bundle_root/rel
            ordinary(target)
            if member.is_dir():
                target.mkdir(parents=True,exist_ok=True)
            else:
                target.parent.mkdir(parents=True,exist_ok=True)
                with archive.open(member) as source, target.open('xb') as output:
                    shutil.copyfileobj(source,output,1024*1024)
                require(target.stat().st_size==member.file_size,'Restored member size differs')
                regular(target); regular_count += 1
            if mode & 0o777:
                target.chmod(mode & 0o777)
    source, plan_path = args.bundle_root/SOURCE_PATH, args.bundle_root/PLAN_PATH
    require(file_sha(source)==SOURCE_SHA and source.stat().st_size==155255,'Restored source differs')
    require(file_sha(plan_path)==PLAN_SHA,'Restored plan differs')
    plan = json.loads(plan_path.read_text())['modules']
    require(len(plan)==1 and plan[0]['path']==SOURCE_PATH and len(plan[0]['endpoints'])==83,
            'Expected one exact 83-endpoint target')
    require(not source.with_suffix('.olean').exists(),'No target object may be restored')
    restore_path = args.bundle_root/'publication/hosted_restore_manifest.json'
    require(file_sha(restore_path)==RESTORE_MANIFEST_SHA,'Restore manifest pin differs')
    imported_pairs = json.loads(restore_path.read_text())['project_import_pairs']
    require(len(imported_pairs)==6,'Expected six accepted import pairs')
    for row in imported_pairs:
        for kind in ['source','object']:
            path = args.bundle_root/relative(row[kind+'_path'])
            regular(path)
            require(file_sha(path)==row[kind+'_sha256'],'Imported pair differs: '+row['module'])
    return {'status':'EXACT_INPUTS_RESTORED_NO_NATIVE_EXECUTION','archive_sha256':ARCHIVE_SHA,
        'archive_bytes':ARCHIVE_BYTES,'archive_path':str(args.archive),'bundle_root':str(args.bundle_root),
        'transport_manifest_sha256':TRANSPORT_SHA,'parts':part_receipts,'archive_members':len(entries),
        'regular_files_restored':regular_count,'source_sha256':file_sha(source),'plan_sha256':file_sha(plan_path),
        'endpoint_count':83,'target_object_absent':True,'accepted_import_pairs':imported_pairs,
        'native_processes_launched':0,'new_acceptance':0}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packet',type=Path,required=True)
    parser.add_argument('--bundle-root',type=Path,required=True)
    parser.add_argument('--archive',type=Path,required=True)
    parser.add_argument('--receipt',type=Path,required=True)
    args = parser.parse_args()
    for name in ['packet','bundle_root','archive','receipt']:
        setattr(args,name,getattr(args,name).absolute())
    ordinary(args.receipt)
    require(not args.receipt.exists(),'Fresh restore receipt required')
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    code = 0
    try:
        result = restore(args)
    except Exception as error:
        code = 1
        result = {'status':'INPUT_RESTORE_FAILED','error_type':type(error).__name__,'error':str(error),
                  'native_processes_launched':0,'new_acceptance':0}
    result.update(started_at=started,finished_at=datetime.datetime.now(datetime.timezone.utc).isoformat())
    args.receipt.parent.mkdir(parents=True,exist_ok=True)
    args.receipt.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,sort_keys=True))
    return code


if __name__=='__main__':
    raise SystemExit(main())
