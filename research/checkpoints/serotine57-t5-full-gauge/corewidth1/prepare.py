#!/usr/bin/env python3
"""Seal only the fixed two-source standalone research gate; no native execution."""
from pathlib import Path
import ast
import hashlib
import json
import yaml

BASE = Path(__file__).resolve().parent
PACKET = BASE / 'payload/research/ci/serotine57_t5_corewidth'
OLD = Path('/workspace/scratch/507438cf877e/gauge/hosted_verify/common2/payload/.github/workflows/serotine57-t5-gauge-verify.yml')
PARENT = '0d98f55f33f7d7a5c2e674b6d1dec6eb5d55a718'
TOKEN = '__P196_MANIFEST_SHA256__'

def sha(raw): return hashlib.sha256(raw).hexdigest()
def load(path): return json.loads(path.read_text())
def save(path, x):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(x, indent=2, sort_keys=True) + '\n')

prefix = '''name: P196 Serotine57 standalone four-family core and width verification
'on':
  push:
    branches:
      - ci/serotine57-t5-gauge
    paths:
      - 'research/ci/serotine57_t5_corewidth/**'
      - '.github/workflows/serotine57-t5-gauge-verify.yml'
permissions:
  contents: read
  actions: read
concurrency:
  group: serotine57-t5-gauge-scoped-verification
  cancel-in-progress: false
jobs:
  standalone-core-width:
    runs-on: ubuntu-24.04
    timeout-minutes: 85
    env:
      LEAN_NUM_THREADS: '1'
      PYTHONDONTWRITEBYTECODE: '1'
      P196_PACKET_PATH: research/ci/serotine57_t5_corewidth
      P196_PUBLICATION_PARENT: 0d98f55f33f7d7a5c2e674b6d1dec6eb5d55a718
      P196_EXPECTED_MANIFEST_SHA256: __P196_MANIFEST_SHA256__
    steps:
      - name: Initialize runner-local evidence paths
        id: initialize
        shell: bash
        run: |
          set -euo pipefail
          P196_EVIDENCE="$RUNNER_TEMP/serotine57-corewidth-verification"
          mkdir -p "$P196_EVIDENCE"
          {
            printf 'P196_EVIDENCE=%s\\n' "$P196_EVIDENCE"
            printf 'P196_TOOLCHAIN_ROOT=%s/serotine57-toolchain/lean-4.19.0-linux\\n' "$RUNNER_TEMP"
            printf 'P196_CHECKER_SOURCE=%s/serotine57-official-checker\\n' "$RUNNER_TEMP"
            printf 'P196_RUN_CPU=%s\\n' "$(python3 -c 'import os; print(min(os.sched_getaffinity(0)))')"
          } >> "$GITHUB_ENV"
      - name: Check out only the immutable standalone research packet
        id: checkout
        uses: actions/checkout@v4
        with:
          ref: ${{ github.sha }}
          fetch-depth: 2
          filter: blob:none
          persist-credentials: false
          sparse-checkout-cone-mode: false
          sparse-checkout: |
            /research/ci/serotine57_t5_corewidth/
            /.github/workflows/serotine57-t5-gauge-verify.yml
      - name: Bind the exact research scope and unchanged canonical tree
        id: scope
        shell: bash
        run: |
          set -euo pipefail
          test "$GITHUB_REF_NAME" = ci/serotine57-t5-gauge
          test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
          git merge-base --is-ancestor "$P196_PUBLICATION_PARENT" HEAD
          git diff --exit-code "$P196_PUBLICATION_PARENT" HEAD -- lean tools .github/workflows/verify.yml
          python3 -I -B "$P196_PACKET_PATH/intake.py" bind \\
            --packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" \\
            --workflow .github/workflows/serotine57-t5-gauge-verify.yml --output "$P196_EVIDENCE"
      - name: Bind immutable donor metadata and fetch the exact original19 binary parts
        id: transport
        env:
          GH_TOKEN: ${{ github.token }}
        shell: bash
        run: |
          set -euo pipefail
          python3 -I -B "$P196_PACKET_PATH/intake.py" transport \\
            --packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" \\
            --output "$RUNNER_TEMP/serotine57-corewidth-transport"
      - name: Download the immutable fresh38 artifact without rebuilding
        id: fresh38_download
        uses: actions/download-artifact@v4
        with:
          artifact-ids: 17795473441
          run-id: 51653028348
          repository: taco-jpg/p196-algorithm
          github-token: ${{ github.token }}
          merge-multiple: true
          path: ${{ runner.temp }}/serotine57-corewidth-fresh38
      - name: Download the immutable accepted Common2 artifact
        id: common2_download
        uses: actions/download-artifact@v4
        with:
          artifact-ids: 17800103506
          run-id: 51665836028
          repository: taco-jpg/p196-algorithm
          github-token: ${{ github.token }}
          merge-multiple: true
          path: ${{ runner.temp }}/serotine57-corewidth-common2
'''

suffix = '''      - name: Bind and copy exactly 53 accepted source-object pairs
        id: intake
        timeout-minutes: 5
        shell: bash
        run: |
          set -euo pipefail
          python3 -I -B "$P196_PACKET_PATH/intake.py" prepare \\
            --packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" \\
            --fresh38 "$RUNNER_TEMP/serotine57-corewidth-fresh38" \\
            --common2 "$RUNNER_TEMP/serotine57-corewidth-common2" \\
            --original19 "$RUNNER_TEMP/serotine57-corewidth-transport/original19-inputs.tar.gz" \\
            --output "$P196_EVIDENCE/inputs" 2>&1 | tee "$P196_EVIDENCE/intake.log"
      - name: Compile and officially replay only Core then Width with imported audits
        id: gate
        continue-on-error: true
        timeout-minutes: 41
        shell: bash
        run: |
          set -euo pipefail
          python3 -I -B "$P196_PACKET_PATH/gate.py" \\
            --packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" \\
            --inputs "$P196_EVIDENCE/inputs" --toolchain "$P196_TOOLCHAIN_ROOT" --checker "$LEAN4CHECKER" \\
            --runtime-receipt "$P196_EVIDENCE/runtime-receipt.json" \\
            --expected-runtime-receipt "$P196_RUNTIME_RECEIPT_SHA256" \\
            --output "$P196_EVIDENCE/gate" 2>&1 | tee "$P196_EVIDENCE/gate.log"
      - name: Preserve all 53 old identities even after a new proof fails
        id: postcheck
        if: always() && steps.intake.outcome == 'success'
        shell: bash
        run: |
          set -euo pipefail
          python3 -I -B "$P196_PACKET_PATH/intake.py" postcheck \\
            --packet "$P196_PACKET_PATH" --expected-manifest "$P196_EXPECTED_MANIFEST_SHA256" \\
            --inputs "$P196_EVIDENCE/inputs" --output "$P196_EVIDENCE"
      - name: Preserve exact controls and actual step outcomes
        id: evidence
        if: always()
        env:
          P196_OUTCOMES: ${{ toJson(steps) }}
        shell: bash
        run: |
          set -euo pipefail
          python3 -B - <<'PY'
          import json,os,pathlib,shutil,hashlib
          out=pathlib.Path(os.environ['P196_EVIDENCE']);out.mkdir(parents=True,exist_ok=True)
          packet=pathlib.Path(os.environ['P196_PACKET_PATH'])
          if packet.is_dir():shutil.copytree(packet,out/'controls/packet')
          workflow=pathlib.Path('.github/workflows/serotine57-t5-gauge-verify.yml')
          if workflow.is_file():shutil.copyfile(workflow,out/'controls/serotine57-t5-gauge-verify.yml')
          transport=pathlib.Path(os.environ['RUNNER_TEMP'])/'serotine57-corewidth-transport'
          if transport.is_dir():
              for file in transport.glob('*.json'):
                  (out/'transport').mkdir(exist_ok=True);shutil.copyfile(file,out/'transport'/file.name)
          (out/'job-outcomes.json').write_text(json.dumps(json.loads(os.environ['P196_OUTCOMES']),indent=2)+'\\n')
          files=[{'path':p.relative_to(out).as_posix(),'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in sorted(out.rglob('*')) if p.is_file()]
          (out/'emitted-files.json').write_text(json.dumps(files,indent=2)+'\\n')
          PY
      - name: Upload actual standalone acceptance or failure evidence
        id: upload
        if: always()
        uses: actions/upload-artifact@v4
        with:
          name: p196-serotine57-corewidth-${{ github.run_id }}-${{ github.run_attempt }}
          path: ${{ runner.temp }}/serotine57-corewidth-verification
          include-hidden-files: true
          if-no-files-found: error
          retention-days: 30
      - name: Require actual new-target gate and unchanged-input postcheck success
        if: always()
        env:
          P196_GATE_OUTCOME: ${{ steps.gate.outcome }}
          P196_POSTCHECK_OUTCOME: ${{ steps.postcheck.outcome }}
        shell: bash
        run: |
          set -euo pipefail
          test "$P196_GATE_OUTCOME" = success
          test "$P196_POSTCHECK_OUTCOME" = success
'''

old = OLD.read_text()
setup = old[old.index('      - name: Install the pinned official Lean 4.19.0 release'):old.index('      - name: Verify and install the exact previously accepted import objects')]
template = prefix + setup + suffix
(PACKET / 'workflow.template.yml').write_text(template)
plan = load(PACKET / 'incoming-core-plan.json')
audits = load(PACKET / 'audits/manifest.json')['snippets']
targets = []
for short, audit in zip(['IncomingFourCore', 'IncomingFourWidth'], audits):
    src = PACKET / ('sources/' + short + '.lean.txt')
    module = 'P196.X07FiveReturnFullGauge.' + short
    apath = 'audits/' + ('CoreAudit' if short.endswith('Core') else 'WidthAudit') + '.lean.txt'
    targets.append({'module':module, 'source_path':'lean/' + module.replace('.', '/') + '.lean',
        'packet_source_path':'sources/' + short + '.lean.txt', 'source_bytes':src.stat().st_size,
        'source_sha256':sha(src.read_bytes()), 'audit_path':apath, 'audit_sha256':sha((PACKET/apath).read_bytes()),
        'endpoints':audit['theorem_endpoint_order'], 'predicate_type_and_body_print':audit['predicate_type_and_body_print']})
assert [r['source_sha256'] for r in targets] == ['b46aa0cc4562310093ac5ee9741d94b1d3faa23442ca4de9e714f08b24be3cab','afb217a991840f1d5e933ef301f3d90cb419e6704dcca83c8015020353c9831e']
files = [{'path':p.relative_to(PACKET).as_posix(),'bytes':p.stat().st_size,'sha256':sha(p.read_bytes())}
         for p in sorted(PACKET.rglob('*')) if p.is_file() and p.name!='input-manifest.json']
c = {'schema':'p196-core-width-standalone-v1','publication_parent':PARENT,
    'canonical_gate':False,'canonical_activation':False,'canonical_ledger_mutations':False,
    'new_trace_sha256':None,'new_canonical_kernel_key':None,'p196_decided':False,
    'old_dependency_builds':0,'old_dependency_replays':0,'accepted_import_count':53,
    'accepted_imports':plan['accepted_imports'],'targets':targets,
    'original19_transport':plan['original19_transport'],
    'overlap_variant_provenance':plan['overlap_variant_provenance'],
    'variant_policy':plan['variant_handling'], 'official_runtime':plan['official_runtime'],
    'allowed_axioms':['propext','Classical.choice','Quot.sound'],
    'resource_limits':{'address_space_bytes':8589934592,'cpu_affinity_count':1,'LEAN_NUM_THREADS':1,
       'module_proof_budget_seconds':1190,'unconditional_cleanup_seconds_max':5},
    'workflow_template_sha256':sha(template.encode()),'files':files}
save(PACKET/'input-manifest.json',c)
manifest_sha=sha((PACKET/'input-manifest.json').read_bytes())
workflow=BASE/'payload/.github/workflows/serotine57-t5-gauge-verify.yml'
workflow.parent.mkdir(parents=True,exist_ok=True);workflow.write_text(template.replace(TOKEN,manifest_sha))
parsed=yaml.safe_load(workflow.read_text())
assert parsed['on']['push']['branches']==['ci/serotine57-t5-gauge']
assert parsed['permissions']=={'contents':'read','actions':'read'}
assert template.count(TOKEN)==1 and workflow.read_text().count(manifest_sha)==1
for p in PACKET.glob('*.py'):ast.parse(p.read_text())
payload=[{'path':p.relative_to(BASE/'payload').as_posix(),'mode':'100644','type':'blob','content':p.read_text()}
         for p in sorted((BASE/'payload').rglob('*')) if p.is_file()]
save(BASE/'publication-files.json',payload)
validation={'status':'SOURCE_ONLY_PACKET_SEALED_NOT_EXECUTED','publication_parent':PARENT,
    'manifest_sha256':manifest_sha,'workflow_sha256':sha(workflow.read_bytes()),'workflow_template_sha256':sha(template.encode()),
    'payload_file_count':len(payload),'manifest_input_count':len(files),'accepted_import_count':53,
    'new_modules':[t['module'] for t in targets],'new_endpoint_count':8,
    'controller_sha256':{p.name:sha(p.read_bytes()) for p in PACKET.glob('*.py')},
    'native_executions':0,'external_mutations':0,'publication_files_sha256':sha((BASE/'publication-files.json').read_bytes())}
save(BASE/'validation.json',validation)
print(json.dumps(validation,indent=2))
