name: E8 PhaseNineFifth two endpoints on admitted Carry-on-Tail624 strict verification

on:
  push:
    branches: [research/e8-hosted-phase-nine-fifth-carry624-01]
    paths:
      - .github/workflows/research-e8-hosted-phase-nine-fifth-carry624-01.yml
      - research/ci/e8_phase_nine_fifth_carry624_native01_v1/**

permissions:
  contents: read
  actions: read

concurrency:
  group: e8-hosted-phase-nine-fifth-carry624-01-exclusive
  cancel-in-progress: false

jobs:
  exact-continuation:
    if: github.repository == 'taco-jpg/p196-algorithm' && github.ref == 'refs/heads/research/e8-hosted-phase-nine-fifth-carry624-01'
    runs-on: ubuntu-24.04
    timeout-minutes: 360
    env:
      PYTHONDONTWRITEBYTECODE: '1'
      PYTHONHASHSEED: '0'
      PYTHONOPTIMIZE: '0'
      LEAN_NUM_THREADS: '1'
      CONTROL_REL: research/ci/e8_phase_nine_fifth_carry624_native01_v1
      WRAPPER_PLAN_SHA256: '6d5e12e81d98867950f6fcae5c75e1172fbd3edd6962131e5e31a375b4230f1a'
    steps:
      - uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        timeout-minutes: 3
        with:
          fetch-depth: 1
          persist-credentials: false
          sparse-checkout-cone-mode: false
          sparse-checkout: |
            /.github/workflows/research-e8-hosted-phase-nine-fifth-carry624-01.yml
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/PARTS.json
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-000.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-001.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-002.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-003.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-004.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-005.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-006.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-007.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-008.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-009.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-010.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-011.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-012.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-013.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-014.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-015.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-016.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-017.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-018.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-019.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-020.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-021.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-022.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-023.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-024.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-025.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-026.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-027.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-028.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-029.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-030.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-031.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-032.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-033.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-034.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-035.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-036.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-037.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-038.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-039.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-040.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-041.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-042.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-043.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-044.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-045.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-046.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-047.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-048.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-049.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-050.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-051.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-052.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-053.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-054.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-055.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-056.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-057.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-058.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-059.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-060.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-061.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-062.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-063.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-064.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-065.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-066.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/part-067.bin
            /reports/research/EightCarry08AfterTail623Intake01/52141792589/original_output/packed/PACK_RECEIPT.json
            /research/ci/e8_phase_nine_fifth_carry624_native01_v1/assets/FREEZE_RECEIPT.json
            /research/ci/e8_phase_nine_fifth_carry624_native01_v1/assets/phase_nine_fifth_carry624_source.bundle
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-000.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-001.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-002.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-003.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-004.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-005.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-006.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-007.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-008.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-009.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-010.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-011.bin
            /research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/part-012.bin
            /research/ci/e8_hosted_native6_wrapper_v1/evidence/intake243_inventory.json
            /research/ci/e8_hosted_native6_wrapper_v1/install_runtime_original.py
            /research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py
            /research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py
            /research/ci/e8_hosted_native6_wrapper_v1/runtime_download_original.py
            /research/ci/e8_phase_nine_fifth_carry624_native01_v1/display_original_failed_target_logs.py
            /research/ci/e8_phase_nine_fifth_carry624_native01_v1/pack_native.py
            /research/ci/e8_phase_nine_fifth_carry624_native01_v1/reassemble_carry624.py
            /research/ci/e8_phase_nine_fifth_carry624_native01_v1/restore_carry624.py
            /research/ci/e8_phase_nine_fifth_carry624_native01_v1/run_native.py
            /research/ci/e8_phase_nine_fifth_carry624_native01_v1/wrapper_plan.json

      - name: Preserve actual job metadata and frozen controls
        id: preflight
        timeout-minutes: 1
        shell: bash
        run: |
          set -euo pipefail
          export JOB_ROOT="$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01"
          test ! -e "$JOB_ROOT"
          mkdir -m 700 "$JOB_ROOT"
          mkdir "$JOB_ROOT/evidence"
          python3 - <<'PY'
          import ast,hashlib,json,os,pathlib,shutil,yaml
          if not __debug__: raise RuntimeError('Python optimization is not permitted')
          root=pathlib.Path(os.environ['JOB_ROOT'])
          controls=pathlib.Path(os.environ['GITHUB_WORKSPACE'])
          plan_path=controls/os.environ['CONTROL_REL']/'wrapper_plan.json'
          raw=plan_path.read_bytes()
          assert hashlib.sha256(raw).hexdigest()==os.environ['WRAPPER_PLAN_SHA256']
          plan=json.loads(raw)
          assert plan['binding_status']=='FROZEN_READY'
          assert os.environ['GITHUB_RUN_ATTEMPT']=='1'
          saved=root/'evidence/controls';saved.mkdir()
          assert plan['wrapper']['sha256']=='57d8a734e9d0d5a8e702ff97eb7e1b252439d7be0fa14573a17daacf2581af19'
          assert plan['wrapper']['bytes']==21571
          assert plan['helpers']['packer']['sha256']=='9583731dded5e5dc06e57fbd2d35e5ccd0caf6bdfe612676fa289d3dc9c68d00'
          assert plan['helpers']['packer']['bytes']==35836
          workflow=controls/'.github/workflows/research-e8-hosted-phase-nine-fifth-carry624-01.yml'
          parsed=yaml.load(workflow.read_text(),Loader=yaml.BaseLoader)
          job=parsed['jobs']['exact-continuation']
          assert job['timeout-minutes']=='360'
          assert sum(int(step['timeout-minutes']) for step in job['steps'])==359
          entries=[plan['wrapper'],*plan['helpers'].values()]
          for b in entries:
              p=controls/b['path'];assert p.is_file() and not p.is_symlink()
              assert p.stat().st_size==b['bytes'] and hashlib.sha256(p.read_bytes()).hexdigest()==b['sha256']
              ast.parse(p.read_text(encoding='utf-8'))
              q=saved/b['path'];q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
          for key in ('parts_manifest','delta_parts_manifest','original_delta_pack_receipt'):
              b=plan['intake_transport'][key];p=controls/b['path']
              assert p.is_file() and not p.is_symlink() and p.resolve().is_relative_to(controls.resolve())
              assert p.stat().st_size==b['bytes'] and hashlib.sha256(p.read_bytes()).hexdigest()==b['sha256']
              q=saved/b['path'];q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,q)
          shutil.copyfile(workflow,saved/'workflow.yml')
          (root/'evidence/PARSER_VALIDATION.json').write_text(json.dumps({'python_ast':'PASS','yaml_parse':'PASS','yaml_version':yaml.__version__},sort_keys=True)+'\n')
          shutil.copyfile(plan_path,saved/'wrapper_plan.json')
          job={k:os.environ[k] for k in ['GITHUB_REPOSITORY','GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','GITHUB_REF_NAME']}
          job['proof_gate_invoked']=False
          (root/'evidence/JOB_STARTED.json').write_text(json.dumps(job,indent=2,sort_keys=True)+'\n')
          PY

      - name: Reconstruct exact base and delta ZIPs from opaque repository parts
        id: reconstruct
        timeout-minutes: 2
        shell: bash
        run: |
          set -euo pipefail
          timeout --signal=TERM --kill-after=10s 90s python3 "research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py" --manifest "$GITHUB_WORKSPACE/research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/PARTS.json" --manifest-sha256 "6339a5832ef8eca343800c57ed0ee634876e08ed010c262e3d1f84de7b263a22" --output "$GITHUB_WORKSPACE/research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_content.zip" --receipt "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01/evidence/intake_parts_reconstruction.json"
          timeout --signal=TERM --kill-after=10s 90s python3 "$CONTROL_REL/reassemble_carry624.py" --repository-root "$GITHUB_WORKSPACE" --manifest "$GITHUB_WORKSPACE/reports/research/EightCarry08AfterTail623Intake01/52141792589/original_member_parts/17990293410/packed/intake_delta_content.zip/PARTS.json" --manifest-sha256 "5d7b942ca86b904443047411ac01a9268fa64e989fd6f2a3eb024fab304231ea" --output "$GITHUB_WORKSPACE/reports/research/EightCarry08AfterTail623Intake01/52141792589/original_output/packed/intake_delta_content.zip" --receipt "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01/evidence/intake_delta_parts_reconstruction.json" > "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01/evidence/intake_delta_parts.stdout.log" 2> "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01/evidence/intake_delta_parts.stderr.log"

      - name: Restore pinned decompressor package
        id: decompressor
        timeout-minutes: 2
        shell: bash
        run: |
          set -euo pipefail
          python3 -m pip install --disable-pip-version-check --no-input --no-deps --target "$RUNNER_TEMP/e8-zstd" 'zstandard==0.25.0'

      - name: First-attempt guard and exact original runtime transport
        id: transport
        timeout-minutes: 11
        env:
          GH_TOKEN: ${{ github.token }}
        shell: bash
        run: |
          set -euo pipefail
          python3 "$CONTROL_REL/run_native.py" transport --controls "$GITHUB_WORKSPACE" --plan "$GITHUB_WORKSPACE/$CONTROL_REL/wrapper_plan.json" --plan-sha256 "$WRAPPER_PLAN_SHA256" --root "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01"

      - name: Restore exact runtime, source bundle and admitted Carry-on-Tail624 forest ancestry
        id: restore
        timeout-minutes: 22
        env:
          PYTHONPATH: ${{ runner.temp }}/e8-zstd
        shell: bash
        run: |
          set -euo pipefail
          timeout --signal=TERM --kill-after=30s 1260s python3 "$CONTROL_REL/run_native.py" restore --controls "$GITHUB_WORKSPACE" --plan "$GITHUB_WORKSPACE/$CONTROL_REL/wrapper_plan.json" --plan-sha256 "$WRAPPER_PLAN_SHA256" --root "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01"

      - name: PhaseNineFifth and two endpoints through the unchanged strict gate
        id: gate
        timeout-minutes: 301
        shell: bash
        run: |
          set -euo pipefail
          python3 "$CONTROL_REL/run_native.py" gate --controls "$GITHUB_WORKSPACE" --plan "$GITHUB_WORKSPACE/$CONTROL_REL/wrapper_plan.json" --plan-sha256 "$WRAPPER_PLAN_SHA256" --root "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01"

      - name: Preserve original successful or failed native result
        id: package
        if: always() && steps.restore.outcome == 'success' && steps.gate.outcome != 'skipped'
        timeout-minutes: 11
        env:
          ORIGINAL_GATE_OUTCOME: ${{ steps.gate.outcome }}
        shell: bash
        run: |
          set -euo pipefail
          if [ "$ORIGINAL_GATE_OUTCOME" = failure ]; then
            (
              set +e
              diagnostic_source="$GITHUB_WORKSPACE/research/ci/e8_phase_nine_fifth_carry624_native01_v1/display_original_failed_target_logs.py"
              if [ -f "$diagnostic_source" ] && [ ! -L "$diagnostic_source" ] && [ "$(stat -c '%s' "$diagnostic_source")" = '10490' ] && printf '%s  %s\n' '20e1e8068a03045d63f622f9a4bca42208b169a241ee65e2cf9963a5da3d7fe8' "$diagnostic_source" | sha256sum --check --status; then
                if diagnostic_token="$(python3 -I -B -c 'import secrets; print("e8-diagnostic-"+secrets.token_hex(24))')"; then
                  diagnostic_status=0
                  timeout --signal=TERM --kill-after=2s 12s python3 -I -B "$diagnostic_source" --root "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01" --plan "$GITHUB_WORKSPACE/$CONTROL_REL/wrapper_plan.json" --plan-sha256 "$WRAPPER_PLAN_SHA256" --command-token "$diagnostic_token" || diagnostic_status=$?
                  printf '\n::%s::\n' "$diagnostic_token"
                  if [ "$diagnostic_status" -ne 0 ]; then
                    printf '%s\n' '{"diagnostic":"DISPLAY_UNAVAILABLE_OR_REFUSED_OR_TIMED_OUT","original_package_still_required":true}'
                  fi
                else
                  printf '%s\n' '{"diagnostic":"COMMAND_TOKEN_UNAVAILABLE","original_package_still_required":true}'
                fi
              else
                printf '%s\n' '{"diagnostic":"DISPLAY_HELPER_ABSENT_OR_PIN_MISMATCH","original_package_still_required":true}'
              fi
              exit 0
            ) || true
          fi
          python3 "$CONTROL_REL/run_native.py" package --controls "$GITHUB_WORKSPACE" --plan "$GITHUB_WORKSPACE/$CONTROL_REL/wrapper_plan.json" --plan-sha256 "$WRAPPER_PLAN_SHA256" --root "$RUNNER_TEMP/e8-hosted-phase-nine-fifth-carry624-01"

      - name: Upload complete new gate and preservation evidence
        id: archive
        if: always()
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02
        timeout-minutes: 3
        with:
          name: e8-hosted-phase-nine-fifth-carry624-01-${{ github.run_id }}-${{ github.run_attempt }}
          if-no-files-found: error
          retention-days: 90
          compression-level: 1
          include-hidden-files: true
          path: |
            ${{ runner.temp }}/e8-hosted-phase-nine-fifth-carry624-01/evidence/**
            ${{ runner.temp }}/e8-hosted-phase-nine-fifth-carry624-01/receipts/**
            ${{ runner.temp }}/e8-hosted-phase-nine-fifth-carry624-01/native_context.json
            ${{ runner.temp }}/e8-hosted-phase-nine-fifth-carry624-01/accepted_parent/RESTORATION_ACTION.json
            ${{ runner.temp }}/e8-hosted-phase-nine-fifth-carry624-01/accepted_parent/RESTORATION_FAILURE.json
            ${{ runner.temp }}/e8-hosted-phase-nine-fifth-carry624-01/history/**
            ${{ runner.temp }}/e8-hosted-phase-nine-fifth-carry624-01/result_packet/**

      - name: Record actual archive identity and terminal outcome
        id: terminal
        if: always()
        timeout-minutes: 1
        env:
          GATE_OUTCOME: ${{ steps.gate.outcome }}
          PACKAGE_OUTCOME: ${{ steps.package.outcome }}
          ARCHIVE_OUTCOME: ${{ steps.archive.outcome }}
          ACTUAL_ARTIFACT_ID: ${{ steps.archive.outputs.artifact-id }}
          ACTUAL_ARTIFACT_DIGEST: ${{ steps.archive.outputs.artifact-digest }}
        shell: bash
        run: |
          set -euo pipefail
          python3 - <<'PY'
          import json,os,pathlib,re
          root=pathlib.Path(os.environ['RUNNER_TEMP'])/'e8-hosted-phase-nine-fifth-carry624-01';(root/'evidence').mkdir(parents=True,exist_ok=True)
          d={k:os.environ[k] for k in ['GATE_OUTCOME','PACKAGE_OUTCOME','ARCHIVE_OUTCOME','ACTUAL_ARTIFACT_ID','ACTUAL_ARTIFACT_DIGEST']}
          retained=d['ARCHIVE_OUTCOME']=='success' and d['ACTUAL_ARTIFACT_ID'].isdigit() and bool(re.fullmatch(r'(sha256:)?[0-9a-f]{64}',d['ACTUAL_ARTIFACT_DIGEST']))
          d.update(status='VERIFIED_NEW_GATE_RETAINED' if retained and d['GATE_OUTCOME']==d['PACKAGE_OUTCOME']=='success' else 'FAILED_OR_INCOMPLETE_PRESERVED_AS_AVAILABLE',original622_recompiled=False,original622_replayed=False)
          (root/'evidence/ACTUAL_UPLOAD.json').write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
          with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as s:s.write('```json\n'+json.dumps(d,indent=2,sort_keys=True)+'\n```\n')
          PY

      - name: Preserve small actual upload receipt
        id: receipt_archive
        if: always()
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02
        timeout-minutes: 1
        with:
          name: e8-hosted-phase-nine-fifth-carry624-01-receipt-${{ github.run_id }}-${{ github.run_attempt }}
          if-no-files-found: error
          retention-days: 90
          path: ${{ runner.temp }}/e8-hosted-phase-nine-fifth-carry624-01/evidence/ACTUAL_UPLOAD.json

      - name: Require gate, preservation and both archive actions
        if: always()
        timeout-minutes: 1
        env:
          GATE_OUTCOME: ${{ steps.gate.outcome }}
          PACKAGE_OUTCOME: ${{ steps.package.outcome }}
          ARCHIVE_OUTCOME: ${{ steps.archive.outcome }}
          RECEIPT_OUTCOME: ${{ steps.receipt_archive.outcome }}
        shell: bash
        run: |
          set -euo pipefail
          test "$GATE_OUTCOME" = success
          test "$PACKAGE_OUTCOME" = success
          test "$ARCHIVE_OUTCOME" = success
          test "$RECEIPT_OUTCOME" = success
          python3 - <<'PY'
          import json,os,pathlib
          p=pathlib.Path(os.environ['RUNNER_TEMP'])/'e8-hosted-phase-nine-fifth-carry624-01/evidence/ACTUAL_UPLOAD.json'
          assert json.loads(p.read_text())['status']=='VERIFIED_NEW_GATE_RETAINED'
          PY
