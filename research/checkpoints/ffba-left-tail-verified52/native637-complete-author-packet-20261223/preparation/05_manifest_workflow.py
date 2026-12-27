from common import *

C = O / 'controls'
plan = load(C / 'target_plan.json')
emit('controls/README.md', '''# Native637 whole-ten exclusion — inactive controls

Fixed base ddb56ad63905c00da5e9a1c4b7a6c75606862b99; accepted authority653.
Exactly40 reviewed pending modules,413 theorem bodies and242 explicit audits use the exact319 accepted import closure. Original636 supplies318 source/object pairs and the saved runtime ZIP. The unchanged Cap505 original614 provider supplies one separately authenticated pair; the new consumer checks its historical receipt against the current653 catalog and rejects overlap.

Root alone owns candidate construction, activation and original intake. This packet does not compile, replay or accept any already-accepted module. The trusted builder, installer, historical downloader and all native resource guards remain literal. The only preflight source change is its exact two-provider assertion; all real-resource checks remain unchanged.

All40 source bytes and complete independent source reports are retained. No Window diagnostic or newer t9/t16 module is added. The new40 objects, if produced in a future original run, remain unaccepted until Root's original intake. Failure retains the exact completed prefix, active original receipt/result and partial evidence without retry.

The two new enclosing ZIP paths listed in ROOT_SCOPE and target_plan are excluded only from artifact upload. No deletion or input-copy change is made. Upstream artifacts, every copied source/object, saved runtime ZIP, full receipts, controls and partial native evidence remain retained.
''')
put('controls/runtime_provider_metadata.json', {'schema': 'p196-native637-existing-runtime-transport/v1',
    'runtime': plan['runtime'], 'restoration_source': pin(read(C / 'restore_runtime36.py')),
    'installer': pin(read(C / 'install_runtime36.py')),
    'historical_downloader': pin(read(C / 'historical_inventory_downloader.py')),
    'runtime_provider': 'original636', 'original614_runtime_bodies': 0,
    'additional_runtime_downloads': 0, 'tool_execution_during_restoration': False,
    'resources': plan['resources'], 'native_resource_changes': False})
manifest = {'schema': 'p196-native637-runtime-controls-manifest/v1',
    'status': 'INACTIVE_FIXED40_PROVIDER_AND_CONTROL_REVIEW_REQUIRED',
    'files': [{'path': p.relative_to(C).as_posix(), 'sha256': pin(read(p))['sha256'], 'bytes': p.stat().st_size}
              for p in sorted(C.rglob('*')) if p.is_file() and p.name not in ('controls_manifest.json', 'workflow.template.yml.txt', 'SECTION_MANIFEST.json')],
    'python_asts': ['run_new_targets.py', 'restore_runtime36.py', 'validate_static.py', 'trusted_build.py', 'install_runtime36.py', 'historical_inventory_downloader.py'],
    'provider_input_manifests': ['provider_inputs/original636.json', 'provider_inputs/original614.json'],
    'upload_only_exclusions': plan['upload_only_exclusions'],
    'compiler_calls': 0, 'checker_calls': 0, 'provider_calls': 0, 'ref_actions': 0}
mp = put('controls/controls_manifest.json', manifest)
before = read(B / 'controls/workflow.template.yml.txt').decode()
after = simultaneous(before, {
    pin(read(B / 'controls/controls_manifest.json'))['sha256']: mp['sha256'],
    'FFBA original five-exclusion repair native636': 'FFBA original whole-ten exclusion native637',
    'ci/ffba-five-exclusion-repair636-20261223': BRANCH,
    'native636-five-exclusion-runtime-controls-20261223': CP,
    'original635-selected317-byte-provider-20261223': PP,
    'p196_native636_five_exclusion_remaining': 'p196_native637_whole_ten_exclusion',
    'p196_native636_original635_copy317': 'p196_native637_original636_copy318',
    'p196-native636-five-exclusion': 'p196-native637-whole-ten-exclusion',
    'ffba-native636-five-exclusion': 'ffba-native637-whole-ten-exclusion',
    'p196_native636': 'p196_native637',
    'copy_original635_selected317.py': 'copy_original636_selected318.py',
    'P196_Original635_52037595427.zip': 'P196_Original636_52043100876.zip',
    'Copy the exact317 saved pairs and existing runtime ZIP from original635': 'Copy the exact318 saved pairs and existing runtime ZIP from original636',
    'Run the single repaired target and retain its original evidence': 'Run40 fixed new targets in dependency order and retain original prefix evidence',
    'copy635': 'copy636'})
after = replace_exact(after,
    '            ' + PREFIX + PP + '\n',
    '            ' + PREFIX + PP + '\n            ' + PREFIX + AP + '\n')
secondary = '''      - name: Copy only the exact accepted614 source and object from its retained original
        timeout-minutes: 10
        shell: bash
        env:
          P196_GITHUB_TOKEN: ${{ github.token }}
        run: |
          set -euo pipefail
          packet="$GITHUB_WORKSPACE/REPLACEME"
          python3 -I "$packet/copy_original614_pair.py" \\
            --work "$RUNNER_TEMP/p196_native637_original614_copy1" \\
            2>&1 | tee "$RUNNER_TEMP/p196_native637_preflight/copy614_console.log"
'''.replace('REPLACEME', PREFIX + AP)
after = replace_exact(after, '      - name: Restore the already-copied runtime ZIP without another download or tool execution\n',
    secondary + '      - name: Restore the already-copied runtime ZIP without another download or tool execution\n')
native_lines = [
    '            --work "$RUNNER_TEMP/p196_native637_whole_ten_exclusion" ',
    '            --copy636-work "$RUNNER_TEMP/p196_native637_original636_copy318" ']
native_before = ''.join(line + chr(92) + chr(10) for line in native_lines)
native_after = native_before + '            --copy614-work "$RUNNER_TEMP/p196_native637_original614_copy1" ' + chr(92) + chr(10)
after = replace_exact(after, native_before, native_after)
after = replace_exact(after,
    '            !${{ runner.temp }}/p196_native637_original636_copy318/P196_Original636_52043100876.zip\n',
    '            !${{ runner.temp }}/p196_native637_original636_copy318/P196_Original636_52043100876.zip\n' +
    '            ${{ runner.temp }}/p196_native637_original614_copy1\n' +
    '            !${{ runner.temp }}/p196_native637_original614_copy1/P196_Original614_51961823804.zip\n')
after = replace_exact(after,
    '            ${{ github.workspace }}/' + PREFIX + PP + '\n',
    '            ${{ github.workspace }}/' + PREFIX + PP + '\n' +
    '            ${{ github.workspace }}/' + PREFIX + AP + '\n')
ck('two exact upload-only exclusions', [l.strip()[len('!${{ runner.temp }}/'):] for l in after.splitlines() if l.strip().startswith('!${{ runner.temp }}/')] == plan['upload_only_exclusions'])
ck('single proposed branch selector', after.count(BRANCH) == 2)
wp = emit('controls/workflow.template.yml.txt', after)
delta = load(O / 'preparation/executable_delta_partial.json')
delta['status'] = 'COMPLETE_INACTIVE_NATIVE637_EXECUTABLE_DELTA'
delta['records']['workflow.template.yml.txt'] = edits(before, after)
delta['records']['copy_original636_selected318.py'] = load(O / 'provider/source_delta.json')
delta['unchanged_subjects'] = {name: pin(read(C / name)) for name in ['trusted_build.py', 'install_runtime36.py', 'historical_inventory_downloader.py', 'action_pins.json']}
delta['literal_secondary_provider'] = {'source': pin(read(O / 'provider614/copy_original614_pair.py')),
    'full_packet': pin(read(O / 'provider614/COMPLETE_AUTHOR_MAP.json')),
    'no_changes': True, 'current_merge_consumer_newly_reviewable': True}
put('preparation/execution_delta.json', delta)
put('preparation/upload_exclusions.json', {'schema': 'p196-native637-two-exact-enclosing-upload-exclusions/v1',
    'status': 'INACTIVE_TEMPLATE_ONLY_ROOT_EXPLICITLY_AUTHORIZED',
    'paths': plan['upload_only_exclusions'], 'root_authority': load(C / 'root_authority/ROOT_SCOPE.json')['upload_exclusion_authorization'],
    'provider_reads_changed': False, 'deletion': False, 'upstream_original_artifacts_retained': True,
    'all638_proof_bodies_and_runtime_zip_retained': True, 'all_receipts_controls_partial_native_evidence_retained': True,
    'other_exclusions': [], 'workflow': wp})
print(json.dumps({'manifest': mp, 'workflow': wp, 'control_inputs': len(manifest['files']),
    'workflow_hunks': len(delta['records']['workflow.template.yml.txt']['changes']), 'activated': False}, indent=2))
