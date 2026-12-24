#!/usr/bin/env python3
"""Freeze the exact reviewed-repair transport files; no execution authorization."""
import pathlib, json, hashlib
P = pathlib.Path(__file__).resolve().parent
names = ['host_runner.py', 'restore.py', 'workflow.yml.txt', 'artifact_inventory.json',
         'input_byte_locators.json', 'checkpoint_restore_map.json']
files = [{'path': n, 'bytes': (P/n).stat().st_size,
          'sha256': hashlib.sha256((P/n).read_bytes()).hexdigest()} for n in names]
manifest = {
    'schema': 'p196-isolated-hosted-v2-v1',
    'module': 'P196.NeutralNineCap.EightBulkCompleteWidthContinuationV2',
    'source_sha256': 'da454bd193ae43ec15a45625a7d56630421dac6c7296199bfe511b1075878e84',
    'controller_sha256': 'f2a4d91b7c097c9188c38da5f87effc5d802e84e7a17509a79e09feca3843222',
    'input_manifest_sha256': '4b7c3a33f23e460054ce195ee96cb0b8165374accec1b1baa2014d1a5c34436b',
    'independent_controller_review_sha256': '18e1d0e4d2a26684250ed1c4c0737370cb3d9e7118d3eed36924d0f27431999d',
    'independent_source_repair_review_sha256': 'b5cf49f2bae567a97089c7886f0402c31845318dd168813f0ab46fd29232a583',
    'checkpoint_source_commit': 'dbb4565af70d90b11767f50c515aea0661fb3a01',
    'checkpoint_ancestry_commit': '33b9e3866cd5dd547f30250c77dee3aaecc031c3',
    'source_repair_checkpoint_commit': 'fbb30ad534996bde6f61ea686c578a7f4384e9be',
    'failed_first_run': 51660725300,
    'failed_first_source_sha256': '202ad93bdb2e74f248621579ed4517c3f281d183876e84c8832f2da20ce66fa4',
    'failed_first_controller_sha256': '223af09fd108f40a46988b01cbfdcf03e960acb3cea0394902de27f8a2b353c6',
    'failure_checkpoint_commit': 'a6112c9bff52c92a1cad7277a791cf99570b9200',
    'original_controller_modified': False,
    'native_engine_functions_changed': False,
    'source_binding_controller_revision': True,
    'original_native_absolute_root_preserved': True,
    'repair_output_path': '/workspace/scratch/ee28969dc423/evidence/continuation_v2_repair_gate',
    'runtime_artifact_id': 17786433755,
    'accepted_import_artifact_ids': [17787307302, 17787243031],
    'input_pair_count': 155,
    'endpoint_count': 31,
    'stage_count': 13,
    'strict_compile_count': 1,
    'new_module_same_object_replay_count': 1,
    'new_module_imported_audit_groups': 11,
    'restored_file_count': 376,
    'limits': {'address_space_bytes': 3221225472, 'cpu_seconds': 1200,
               'wall_seconds': 1200, 'threads': 1},
    'host_files': files,
    'workflow_filename': 'research-serotine24-continuation-v2-hosted.yml',
    'workflow_trigger_ref': 'refs/heads/research/serotine24-continuation-v2-hosted-31-20261224',
    'accepted_proof_rebuilds': 0,
    'accepted_proof_replays': 0,
    'new_dependency_archive_created': False,
    'separate_six_or_new_23_certificate_included': False,
    'proof_credit_at_freeze': 0,
    'status_at_freeze': 'SOURCE_AND_PYTHON_ONLY_REPAIRED_NOT_COMPILED',
}
(P/'host_manifest.json').write_text(json.dumps(manifest, indent=2, sort_keys=True)+'\n')
print(json.dumps({'path': str(P/'host_manifest.json'),
                  'sha256': hashlib.sha256((P/'host_manifest.json').read_bytes()).hexdigest(),
                  'host_files': files}, indent=2))
