name: E8 accepted Sixth03 prefix metadata intake over Carry624
on:
  push:
    branches: [research/e8-sixth-after-carry624-intake02]
    paths:
      - .github/workflows/research-e8-sixth-after-carry624-intake02.yml
      - research/ci/e8_sixth_after_carry624_intake02_v1/**
permissions:
  contents: read
  actions: read
concurrency:
  group: e8-sixth-after-carry624-intake02-exclusive
  cancel-in-progress: false
jobs:
  original-prefix-intake:
    if: github.repository == 'taco-jpg/p196-algorithm' && github.ref == 'refs/heads/research/e8-sixth-after-carry624-intake02'
    runs-on: ubuntu-24.04
    timeout-minutes: 140
    env:
      PYTHONDONTWRITEBYTECODE: '1'
      PYTHONOPTIMIZE: '0'
      PYTHONHASHSEED: '0'
      LEAN_NUM_THREADS: '1'
      CONTROL_REL: research/ci/e8_sixth_after_carry624_intake02_v1
      PREFIX_PLAN_SHA256: '8191ce3cf57907dfb8b1dc0621002bb0cda604703f9b0b04daee93281d51d7f6'
    steps:
      - name: Check out frozen metadata controls
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        timeout-minutes: 5
        with:
          fetch-depth: 1
          persist-credentials: false
          sparse-checkout: |
            /.github/workflows/research-e8-sixth-after-carry624-intake02.yml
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
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/PARTS.json
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-000.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-001.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-002.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-003.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-004.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-005.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-006.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-007.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-008.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-009.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-010.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-011.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-012.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-013.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-014.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-015.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-016.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-017.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-018.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-019.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-020.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-021.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-022.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-023.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-024.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-025.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-026.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/part-027.bin
            /reports/research/EightSixth03Carry624Native01/52173257909/original_output/result_packet/native_source/native_source.bundle
            /reports/research/EightSixth03Carry624Native01/52173257909/original_output/result_packet/transport_artifact.json
            /research/ci/e8_sixth_after_carry624_intake02_v1/ORIGINAL_ARCHIVE_DIRECTORY.json
            /research/ci/e8_sixth_after_carry624_intake02_v1/accepted_sixth_root.json
            /research/ci/e8_sixth_after_carry624_intake02_v1/accepted_carry_root.json
            /research/ci/e8_sixth_after_carry624_intake02_v1/actual_parent/source_pins.json
            /research/ci/e8_sixth_after_carry624_intake02_v1/actual_result/source_pins.json
            /research/ci/e8_sixth_after_carry624_intake02_v1/hosted_prefix_intake.py
            /research/ci/e8_sixth_after_carry624_intake02_v1/intake_after_scalar_moving622_c458_history.py
            /research/ci/e8_sixth_after_carry624_intake02_v1/intake_after_scalar_moving622_c6b42d5_history.py
            /research/ci/e8_sixth_after_carry624_intake02_v1/intake_after_scalar_moving622_reuse.py
            /research/ci/e8_sixth_after_carry624_intake02_v1/intake_delta_content_transport_after622_v1.py
            /research/ci/e8_sixth_after_carry624_intake02_v1/plan.json
            /research/ci/e8_sixth_after_carry624_intake02_v1/reassemble_sixth_original.py
            /research/ci/e8_sixth_after_carry624_intake02_v1/reassemble_carry624.py
            /research/ci/e8_sixth_after_carry624_intake02_v1/restore_carry624.py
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
            /research/ci/e8_hosted_native6_wrapper_v1/intake_content_transport_v2.py
            /research/ci/e8_hosted_native6_wrapper_v1/reassemble_intake_parts.py
          sparse-checkout-cone-mode: false
      - name: Preserve first-attempt context and exact runner
        id: preflight
        timeout-minutes: 1
        shell: bash
        run: |
          set -euo pipefail
          export PREFIX_ROOT="$RUNNER_TEMP/e8-sixth-after-carry624-intake02"
          test ! -e "$PREFIX_ROOT"
          test ! -e "$GITHUB_WORKSPACE/e8-sixth-after-carry624-intake02-source"
          mkdir -m 700 "$PREFIX_ROOT"
          mkdir "$PREFIX_ROOT/evidence"
          python3 - <<'PY'
          import ast,hashlib,json,os,pathlib,shutil,subprocess
          root=pathlib.Path(os.environ['PREFIX_ROOT'])
          controls=pathlib.Path(os.environ['GITHUB_WORKSPACE'])
          assert os.environ['GITHUB_REPOSITORY']=='taco-jpg/p196-algorithm'
          assert os.environ['GITHUB_REF_NAME']=='research/e8-sixth-after-carry624-intake02'
          assert os.environ['GITHUB_RUN_ATTEMPT']=='1'
          assert os.environ['GITHUB_EVENT_NAME']=='push'
          assert os.environ['GITHUB_JOB']=='original-prefix-intake'
          head=subprocess.run(['git','rev-parse','HEAD'],cwd=controls,check=True,capture_output=True,text=True).stdout.strip()
          assert head==os.environ['GITHUB_SHA']
          plan_path=controls/os.environ['CONTROL_REL']/'plan.json'
          raw=plan_path.read_bytes()
          assert hashlib.sha256(raw).hexdigest()==os.environ['PREFIX_PLAN_SHA256']
          plan=json.loads(raw);runner=plan['runner']
          rel=pathlib.PurePosixPath(runner['path'])
          assert not rel.is_absolute() and '..' not in rel.parts
          source=controls/rel
          assert source.is_file() and not source.is_symlink()
          assert source.stat().st_size==runner['bytes']
          assert hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']
          ast.parse(source.read_text(encoding='utf-8'),filename=str(source))
          saved=root/'evidence/controls';saved.mkdir()
          shutil.copyfile(plan_path,saved/'plan.json')
          shutil.copyfile(source,saved/'hosted_prefix_intake.py')
          parts=plan['helpers']['result_parts']
          rel=pathlib.PurePosixPath(parts['path'])
          assert not rel.is_absolute() and '..' not in rel.parts
          helper=controls/rel
          assert helper==helper.resolve() and helper.is_file() and not helper.is_symlink()
          assert helper.stat().st_size==parts['bytes']
          assert hashlib.sha256(helper.read_bytes()).hexdigest()==parts['sha256']
          ast.parse(helper.read_text(encoding='utf-8'),filename=str(helper))
          shutil.copyfile(helper,saved/'reassemble_sixth_original.py')
          current=plan['result_intake']
          current_binding={'path':current['controller_path'],'sha256':current['controller_sha256'],'bytes':current['controller_bytes']}
          for name,binding in [('intake_after_scalar_moving622_reuse.py',current_binding),('intake_delta_content_transport_after622_v1.py',plan['helpers']['result_content']),('intake_after_scalar_moving622_c458_history.py',plan['helpers']['historical_result_intake']),('intake_after_scalar_moving622_c6b42d5_history.py',plan['helpers']['historical_parent_reuse_intake'])]:
              rel=pathlib.PurePosixPath(binding['path'])
              assert not rel.is_absolute() and '..' not in rel.parts
              helper=controls/rel
              assert helper==helper.resolve() and helper.is_file() and not helper.is_symlink()
              assert helper.stat().st_size==binding['bytes']
              assert hashlib.sha256(helper.read_bytes()).hexdigest()==binding['sha256']
              ast.parse(helper.read_text(encoding='utf-8'),filename=str(helper))
              shutil.copyfile(helper,saved/name)
          context={k:os.environ[k] for k in ['GITHUB_REPOSITORY','GITHUB_RUN_ID','GITHUB_RUN_ATTEMPT','GITHUB_SHA','GITHUB_REF_NAME','GITHUB_JOB','GITHUB_EVENT_NAME','GITHUB_WORKFLOW_REF']}
          context.update(plan_sha256=os.environ['PREFIX_PLAN_SHA256'],controls_head=head,proof_actions=0,runtime_downloads=0)
          started={'status':'STARTED','wrapper_plan_sha256':os.environ['PREFIX_PLAN_SHA256'],'context':{'repository':os.environ['GITHUB_REPOSITORY'],'branch':os.environ['GITHUB_REF_NAME'],'workflow_path':'.github/workflows/research-e8-sixth-after-carry624-intake02.yml','workflow_source_commit':os.environ['GITHUB_SHA'],'run_id':os.environ['GITHUB_RUN_ID'],'run_attempt':os.environ['GITHUB_RUN_ATTEMPT']},'github_context':context}
          (root/'evidence/JOB_STARTED.json').write_text(json.dumps(started,indent=2,sort_keys=True)+'\n')
          PY
      - name: Check out the exact original source base
        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262
        timeout-minutes: 3
        with:
          ref: d788998ed6ac44d7ec5c3549ab48990e47ec417d
          path: e8-sixth-after-carry624-intake02-source
          fetch-depth: 0
          filter: blob:none
          persist-credentials: false
      - name: Reconstruct saved Sixth03 original and exact result member
        id: reconstruct
        timeout-minutes: 2
        shell: bash
        run: |
          set -euo pipefail
          mkdir "$RUNNER_TEMP/e8-sixth-after-carry624-intake02/saved_originals"
          mkdir -p "$GITHUB_WORKSPACE/reports/research/EightSixth03Carry624Native01/52173257909/original_output/result_packet"
          timeout --signal=TERM --kill-after=30s 90s python3 "$CONTROL_REL/reassemble_sixth_original.py" --repository-root "$GITHUB_WORKSPACE" --manifest "$GITHUB_WORKSPACE/reports/research/EightSixth03Carry624Native01/52173257909/original_archives/18002532410/PARTS.json" --manifest-sha256 "c843299bb0a977ec5963362ed51dd8ef7582518bcde14d50282982fc6a31cca1" --directory "$GITHUB_WORKSPACE/$CONTROL_REL/ORIGINAL_ARCHIVE_DIRECTORY.json" --directory-sha256 "c7e4feb50cb1e452b53ffa768e099ac1b60f1f7fd599de4c4e9e526657f4cfea" --output "$GITHUB_WORKSPACE/reports/research/EightSixth03Carry624Native01/52173257909/original_output/result_packet/native_result.zip" --receipt "$RUNNER_TEMP/e8-sixth-after-carry624-intake02/evidence/sixth-original-reconstruction.json"
      - name: Restore the exact accepted Carry624 forest and source bundle
        id: restore
        timeout-minutes: 22
        env:
          GH_TOKEN: ${{ github.token }}
        shell: bash
        run: |
          set -euo pipefail
          timeout --signal=TERM --kill-after=30s 1260s python3 "$CONTROL_REL/hosted_prefix_intake.py" restore --controls "$GITHUB_WORKSPACE" --plan "$GITHUB_WORKSPACE/$CONTROL_REL/plan.json" --plan-sha256 "$PREFIX_PLAN_SHA256" --root "$RUNNER_TEMP/e8-sixth-after-carry624-intake02" --source-repo "$GITHUB_WORKSPACE/e8-sixth-after-carry624-intake02-source"
      - name: Validate the accepted Sixth03 result from the successful original batch
        id: intake
        timeout-minutes: 62
        shell: bash
        run: |
          set -euo pipefail
          timeout --signal=TERM --kill-after=30s 3660s python3 "$CONTROL_REL/hosted_prefix_intake.py" intake --controls "$GITHUB_WORKSPACE" --plan "$GITHUB_WORKSPACE/$CONTROL_REL/plan.json" --plan-sha256 "$PREFIX_PLAN_SHA256" --root "$RUNNER_TEMP/e8-sixth-after-carry624-intake02" --source-repo "$GITHUB_WORKSPACE/e8-sixth-after-carry624-intake02-source"
      - name: Preserve actual successor through fixed after622 delta transport
        id: pack
        timeout-minutes: 22
        shell: bash
        run: |
          set -euo pipefail
          timeout --signal=TERM --kill-after=30s 1260s python3 "$CONTROL_REL/hosted_prefix_intake.py" pack --controls "$GITHUB_WORKSPACE" --plan "$GITHUB_WORKSPACE/$CONTROL_REL/plan.json" --plan-sha256 "$PREFIX_PLAN_SHA256" --root "$RUNNER_TEMP/e8-sixth-after-carry624-intake02" --source-repo "$GITHUB_WORKSPACE/e8-sixth-after-carry624-intake02-source"
      - name: Upload intake metadata and complete successor transport
        id: archive
        if: always()
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02
        timeout-minutes: 6
        with:
          name: e8-sixth-after-carry624-intake02-${{ github.run_id }}-${{ github.run_attempt }}
          if-no-files-found: error
          retention-days: 90
          compression-level: 1
          include-hidden-files: true
          path: |
            ${{ runner.temp }}/e8-sixth-after-carry624-intake02/evidence/**
            ${{ runner.temp }}/e8-sixth-after-carry624-intake02/accepted624/RESTORATION_ACTION.json
            ${{ runner.temp }}/e8-sixth-after-carry624-intake02/accepted624/RESTORATION_FAILURE.json
            ${{ runner.temp }}/e8-sixth-after-carry624-intake02/prefix_intake/intake_receipt.json
            ${{ runner.temp }}/e8-sixth-after-carry624-intake02/prefix_intake/source_pins.json
            ${{ runner.temp }}/e8-sixth-after-carry624-intake02/prefix_intake/modules.json
            ${{ runner.temp }}/e8-sixth-after-carry624-intake02/prefix_intake/outer_files.json
            ${{ runner.temp }}/e8-sixth-after-carry624-intake02/packed/**
      - name: Preserve incomplete successor if packing failed
        id: fallback
        if: always() && steps.intake.outcome != 'skipped' && steps.pack.outcome != 'success'
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02
        timeout-minutes: 10
        with:
          name: e8-sixth-after-carry624-intake02-incomplete-${{ github.run_id }}-${{ github.run_attempt }}
          if-no-files-found: warn
          retention-days: 90
          compression-level: 1
          include-hidden-files: true
          path: ${{ runner.temp }}/e8-sixth-after-carry624-intake02/prefix_intake/**
      - name: Record actual archive identity and original-intake outcome
        id: terminal
        if: always()
        timeout-minutes: 1
        env:
          RECONSTRUCT_OUTCOME: ${{ steps.reconstruct.outcome }}
          RESTORE_OUTCOME: ${{ steps.restore.outcome }}
          INTAKE_OUTCOME: ${{ steps.intake.outcome }}
          PACK_OUTCOME: ${{ steps.pack.outcome }}
          ARCHIVE_OUTCOME: ${{ steps.archive.outcome }}
          FALLBACK_OUTCOME: ${{ steps.fallback.outcome }}
          ACTUAL_ARTIFACT_ID: ${{ steps.archive.outputs.artifact-id }}
          ACTUAL_ARTIFACT_DIGEST: ${{ steps.archive.outputs.artifact-digest }}
        shell: bash
        run: |
          set -euo pipefail
          python3 - <<'PY'
          import json,os,pathlib,re
          root=pathlib.Path(os.environ['RUNNER_TEMP'])/'e8-sixth-after-carry624-intake02'
          (root/'evidence').mkdir(parents=True,exist_ok=True)
          keys=['RECONSTRUCT_OUTCOME','RESTORE_OUTCOME','INTAKE_OUTCOME','PACK_OUTCOME','ARCHIVE_OUTCOME','FALLBACK_OUTCOME','ACTUAL_ARTIFACT_ID','ACTUAL_ARTIFACT_DIGEST']
          d={k:os.environ[k] for k in keys}
          retained=d['ARCHIVE_OUTCOME']=='success' and d['ACTUAL_ARTIFACT_ID'].isdigit() and bool(re.fullmatch(r'(sha256:)?[0-9a-f]{64}',d['ACTUAL_ARTIFACT_DIGEST']))
          complete=retained and all(d[k]=='success' for k in ['RECONSTRUCT_OUTCOME','RESTORE_OUTCOME','INTAKE_OUTCOME','PACK_OUTCOME'])
          d.update(status='ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS' if complete else 'FAILED_OR_INCOMPLETE_PRESERVED_AS_AVAILABLE',proof_actions=0,runtime_downloads=0,original_sixth_native_retried=False,p196_status='UNDECIDED')
          (root/'evidence/ACTUAL_UPLOAD.json').write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')
          with open(os.environ['GITHUB_STEP_SUMMARY'],'a') as s:s.write('Original prefix intake status: '+d['status']+'\n')
          PY
      - name: Preserve actual upload receipt
        id: receipt_archive
        if: always()
        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02
        timeout-minutes: 2
        with:
          name: e8-sixth-after-carry624-intake02-receipt-${{ github.run_id }}-${{ github.run_attempt }}
          if-no-files-found: error
          retention-days: 90
          path: ${{ runner.temp }}/e8-sixth-after-carry624-intake02/evidence/ACTUAL_UPLOAD.json
      - name: Require completed original intake and preserved transport
        if: always()
        timeout-minutes: 1
        env:
          RECONSTRUCT_OUTCOME: ${{ steps.reconstruct.outcome }}
          RESTORE_OUTCOME: ${{ steps.restore.outcome }}
          INTAKE_OUTCOME: ${{ steps.intake.outcome }}
          PACK_OUTCOME: ${{ steps.pack.outcome }}
          ARCHIVE_OUTCOME: ${{ steps.archive.outcome }}
          RECEIPT_OUTCOME: ${{ steps.receipt_archive.outcome }}
        shell: bash
        run: |
          set -euo pipefail
          test "$RECONSTRUCT_OUTCOME" = success
          test "$RESTORE_OUTCOME" = success
          test "$INTAKE_OUTCOME" = success
          test "$PACK_OUTCOME" = success
          test "$ARCHIVE_OUTCOME" = success
          test "$RECEIPT_OUTCOME" = success
          python3 - <<'PY'
          import json,os,pathlib
          p=pathlib.Path(os.environ['RUNNER_TEMP'])/'e8-sixth-after-carry624-intake02/evidence/ACTUAL_UPLOAD.json'
          assert json.loads(p.read_text())['status']=='ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS'
          PY
