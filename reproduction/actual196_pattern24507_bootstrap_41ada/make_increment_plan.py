#!/usr/bin/env python3
"""Bind three existing accepted increments; no compiler or checker invocation."""
from pathlib import Path
import hashlib
import json
import zipfile

OUT = Path(__file__).resolve().parent
PINS = [
    ('P196_Pattern24507_Accepted_Core_Part000.zip', 227002,
     '2f5cd38dfc4534f8034afe6f3879f2f1cc80b1718577fe76a50fd2d4e9ff466b',
     'libfile_5e81716692a48191b4b77ac9f5910ffc', 'accepted_increment_0000.json', 2),
    ('P196_Pattern24507_Accepted_Parts001_020.zip', 1731546,
     '42405893580f4fd69ab2864e4c40e29f89557b767e3d54387694b5dd63967fdb',
     'libfile_3f25c3998a688191880ff5cfe7cc822e', 'accepted_increment_001_020.json', 20),
    ('P196_Pattern24507_Part021_Recovery_AssemblyCore.zip', 187874,
     'e1a54ed4af783bee885f147378004504776a66824ed24eb006f63e298ef2d85b',
     'libfile_4275e307fee081919db236d731e1a001', 'accepted_increment_021_assembly_core.json', 2),
]


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def need(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    archives, all_modules = [], []
    for name, size, digest, library_id, basename, count in PINS:
        raw = (OUT / 'increment_archives' / name).read_bytes()
        need(len(raw) == size and sha(raw) == digest, 'Archive pin differs')
        with zipfile.ZipFile(OUT / 'increment_archives' / name) as z:
            member = 'post_v13_environment_delta/pattern24507_instances/' + basename
            manifest_raw = z.read(member)
            manifest = json.loads(manifest_raw)
            need(manifest['status'] == 'COMPILE_OFFICIAL_REPLAY_AXIOM_PASS' and
                 len(manifest['modules']) == count, 'Accepted manifest scope differs')
            names = z.namelist()
            need(len(set(names)) == len(names) and
                 set(names) == set(manifest['files']) | {member}, 'Unexpected archive members')
            for path, identity in manifest['files'].items():
                data = z.read(path)
                need(len(data) == identity['bytes'] and sha(data) == identity['sha256'],
                     'Accepted archive member differs: ' + path)
            for row in manifest['modules']:
                receipt_raw = z.read(row['official_receipt'])
                need(sha(receipt_raw) == row['official_receipt_sha256'], 'Official receipt pin')
                receipt = json.loads(receipt_raw)
                pins = {'source': row['source_sha256'], 'object': row['object_sha256']}
                need(receipt['status'] == 'PASS' and receipt['before'] == receipt['after'] and
                     receipt['before'][row['module']] == pins, 'Accepted receipt identity')
                need([x['stage'] for x in receipt['steps']] ==
                     ['official_kernel_replay', 'imported_axiom_audit'], 'Accepted stage set')
                for step in receipt['steps']:
                    log = str(Path(row['official_receipt']).parent / (step['stage'] + '.log'))
                    need(step['returncode'] == 0 and sha(z.read(log)) == step['log_sha256'],
                         'Accepted stage log differs')
                all_modules.append(row['module'])
            archives.append({'file_name': name, 'bytes': size, 'sha256': digest,
                             'library_file_id': library_id, 'library_version': 0,
                             'manifest_path': member, 'manifest_sha256': sha(manifest_raw),
                             'modules': manifest['modules'], 'member_count': len(names)})
    prefix = 'P196.FoldedDFAMonitor.Native22Refutation.Pattern24507Instances.'
    expected = {prefix + 'Core', prefix + 'AssemblyCore'} | {prefix + f'Part{i:03d}' for i in range(22)}
    need(len(all_modules) == len(set(all_modules)) == 24 and set(all_modules) == expected,
         'Completed increment coverage differs')
    value = {'schema': 'p196-pattern24507-completed-increment-restore-v1',
             'status': 'SOURCE_BOUND_PREPARATION_NO_PROOF_EXECUTION', 'archives': archives,
             'accepted_modules': sorted(expected), 'accepted_parts': list(range(22)),
             'official_replays_repeated': 0, 'Lean_invocations': 0,
             'pending_part022_included_as_accepted': False}
    target = OUT / 'completed_increments.json'
    target.write_text(json.dumps(value, indent=2, sort_keys=True) + '\n')
    print(json.dumps({'status': value['status'], 'sha256': sha(target.read_bytes()),
                      'modules': len(expected), 'archives': len(archives)}))


if __name__ == '__main__':
    main()
