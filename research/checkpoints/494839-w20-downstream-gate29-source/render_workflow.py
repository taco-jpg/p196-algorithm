"""Render an inert workflow proposal; does not contact GitHub or execute a gate."""
import argparse
import hashlib
import json
from pathlib import Path
import yaml


class Literal(str):
    pass


class Dumper(yaml.SafeDumper):
    pass


Dumper.add_representer(Literal, lambda d, s: d.represent_scalar("tag:yaml.org,2002:str", s, style="|"))


def render(inputs):
    raw = inputs.read_bytes()
    cfg = json.loads(raw)
    limits = cfg["operating_limits"]
    gate = 'python3 "$GATE_ROOT/gate/gate.py.txt" '
    helper = 'python3 "$GATE_ROOT/gate/w20_accepted_cache.py.txt" '
    canonical = 'python3 tools/verify.py --changed "$FRESH_MAIN_BASE" --report-json "$RUNNER_TEMP/w20-downstream-verification.json"'
    steps = [
        {"uses": "actions/checkout@v4", "with": {"fetch-depth": 0}},
        {"name": "Require completed accepted21 evidence and fetch pinned source commits", "run": Literal(gate + "bootstrap\n")},
        {"name": "Bind exact fresh-main additions, selected sources and original receipts", "env": {"GITHUB_TOKEN": "${{ github.token }}"}, "run": Literal(gate + "sources\n")},
        {"name": "Check current organization tooling and retained evidence before Lean", "run": Literal(
            "python3 -B -m unittest discover -s tools -p 'test_*.py'\n"
            "python3 tools/audit_checkpoints.py --check\n"
            "python3 tools/audit_preservation.py --check\n")},
        {"name": "Install pinned Lean launcher", "run": Literal(
            "curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none\n"
            'echo "$HOME/.elan/bin" >> "$GITHUB_PATH"\n')},
        {"name": "Restore available saved build progress and main dependencies", "id": "build_cache", "uses": "actions/cache/restore@v4", "with": {
            "path": "lean/.lake",
            "key": "w20-downstream-${{ hashFiles('lean/lean-toolchain') }}-${{ github.sha }}-${{ github.run_id }}-${{ github.run_attempt }}",
            "restore-keys": Literal("w20-downstream-${{ hashFiles('lean/lean-toolchain') }}-\nlake-${{ hashFiles('lean/lean-toolchain') }}-\n")}},
        {"name": "Plan exact accepted21 artifact intake", "id": "accepted21_plan", "env": {"GITHUB_TOKEN": "${{ github.token }}"}, "run": Literal(helper + "plan\n")},
        {"name": "Download the exact successful accepted21 artifact", "if": "steps.accepted21_plan.outputs.required == 'true'", "uses": "actions/download-artifact@v4", "with": {
            "artifact-ids": "${{ steps.accepted21_plan.outputs.artifact_id }}", "run-id": "${{ steps.accepted21_plan.outputs.run_id }}",
            "repository": "${{ github.repository }}", "github-token": "${{ github.token }}", "merge-multiple": True,
            "path": "${{ runner.temp }}/w20-accepted-download"}},
        {"name": "Restore authenticated objects and the actual saved ledger", "if": "steps.accepted21_plan.outputs.required == 'true'", "run": Literal(helper + 'install "$RUNNER_TEMP/w20-accepted-download"\n')},
        {"name": "Require all21 original object, trace and actual-ledger identities", "id": "accepted21_ready", "run": Literal(gate + "cache\n")},
        {"name": "Run the unchanged canonical29-module gate", "id": "canonical", "timeout-minutes": limits["canonical_minutes"], "env": {
            "KERNEL_REPLAY_BUDGET_MIN": str(limits["replay_budget_minutes"]), "KERNEL_REPLAY_BATCH_SIZE": str(limits["replay_batch_size"])}, "run": Literal(canonical + "\n")},
        {"name": "Preserve complete failure diagnostics without another build", "if": "failure() && steps.canonical.outcome == 'failure'", "run": Literal(
            "python3 - <<'PY'\n"
            "from pathlib import Path\n"
            "path = Path('lean/.lake/verification-build.log')\n"
            "if path.is_file():\n"
            "    print(path.read_text(errors='replace'))\n"
            "PY\n")},
        {"name": "Save actual build progress, including a failed canonical attempt", "if": "always() && steps.canonical.outcome != 'skipped'", "uses": "actions/cache/save@v4", "with": {
            "path": "lean/.lake", "key": "w20-downstream-${{ hashFiles('lean/lean-toolchain') }}-${{ github.sha }}-${{ github.run_id }}-${{ github.run_attempt }}"}},
        {"name": "Require exact29/11/96 acceptance and preserve the older21 receipts", "run": Literal(gate + "report\n")},
        {"name": "Package accepted owned outputs and the actual saved ledger", "timeout-minutes": 20, "run": Literal('python3 "$GATE_ROOT/gate/bundle.py.txt"\n')},
        {"name": "Upload immutable compact accepted29 build artifact", "id": "accepted_build_artifact", "uses": "actions/upload-artifact@v4", "with": {
            "name": "w20-downstream-accepted-builds-${{ github.sha }}-${{ github.run_id }}-${{ github.run_attempt }}",
            "path": "${{ runner.temp }}/w20-downstream-accepted-builds/", "compression-level": 0, "if-no-files-found": "error", "retention-days": 30}},
        {"name": "Record immutable accepted29 artifact identity", "env": {
            "ACCEPTED_ARTIFACT_ID": "${{ steps.accepted_build_artifact.outputs.artifact-id }}",
            "ACCEPTED_ARTIFACT_URL": "${{ steps.accepted_build_artifact.outputs.artifact-url }}",
            "ACCEPTED_ARTIFACT_DIGEST": "${{ steps.accepted_build_artifact.outputs.artifact-digest }}"}, "run": Literal(gate + "artifact-record\n")},
        {"name": "Regenerate current14-output catalog and verify complete retained evidence", "run": Literal(
            "python3 tools/audit_checkpoints.py --write\n"
            "python3 tools/research_catalog.py --write\n"
            "python3 tools/research_catalog.py --check\n"
            "python3 tools/check_references.py --check\n"
            "python3 tools/audit_checkpoints.py --check\n"
            "python3 tools/audit_preservation.py --check\n")},
        {"name": "Preserve successful evidence on the owned research branch", "env": {"EXPECTED_RESEARCH_BRANCH": cfg["branch"]}, "run": Literal(
            "python3 - <<'PY'\n"
            "import os, subprocess\n"
            "branch = os.environ['EXPECTED_RESEARCH_BRANCH']\n"
            "assert os.environ['GITHUB_REF_NAME'] == branch\n"
            "remote = subprocess.check_output(['git', 'ls-remote', 'origin', 'refs/heads/' + branch], text=True).split()\n"
            "assert remote and remote[0] == os.environ['GITHUB_SHA'], 'Research branch advanced; do not overwrite it.'\n"
            "subprocess.run(['git', 'config', 'user.name', 'github-actions[bot]'], check=True)\n"
            "subprocess.run(['git', 'config', 'user.email', '41898282+github-actions[bot]@users.noreply.github.com'], check=True)\n"
            "subprocess.run(['git', 'add', 'docs', 'reports'], check=True)\n"
            "if subprocess.run(['git', 'diff', '--cached', '--quiet']).returncode:\n"
            "    subprocess.run(['git', 'commit', '-m', 'Record source-bound W20 downstream29 canonical acceptance'], check=True)\n"
            "    subprocess.run(['git', 'push', 'origin', 'HEAD:refs/heads/' + branch], check=True)\n"
            "PY\n")},
        {"name": "Preserve complete gate evidence even after failure", "if": "always()", "uses": "actions/upload-artifact@v4", "with": {
            "name": "w20-downstream-evidence-${{ github.run_id }}-${{ github.run_attempt }}",
            "path": Literal("${{ runner.temp }}/w20-downstream-verification.json\n${{ runner.temp }}/w20-downstream-input-binding.json\n${{ runner.temp }}/w20-main-cache-intake.json\nlean/.lake/verification-build.log\nreports/research/W20DownstreamIntegration/\n"),
            "if-no-files-found": "warn", "retention-days": 30}},
    ]
    return {"name": "research-w20-downstream-canonical", "on": {"push": {"branches": [cfg["branch"]], "paths": [
        cfg["workflow"], "lean/P196/W20ScalarT240/**", "lean/registry.d/W20*.json", cfg["gate_root"] + "/**"]}, "workflow_dispatch": {}},
        "permissions": {"contents": "write", "actions": "read"},
        "concurrency": {"group": "w20-494839-downstream-${{ github.ref }}", "cancel-in-progress": False},
        "env": {"GATE_ROOT": cfg["gate_root"], "INPUTS_SHA256": hashlib.sha256(raw).hexdigest()},
        "jobs": {"canonical": {"runs-on": "ubuntu-latest", "timeout-minutes": limits["job_minutes"], "steps": steps}}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=Path(__file__).parent / "INPUTS.template.json")
    parser.add_argument("--output", type=Path, default=Path(__file__).parent / ".github/workflows/research-w20-downstream.yml.txt")
    args = parser.parse_args()
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(yaml.dump(render(args.inputs), Dumper=Dumper, sort_keys=False, width=120))
    print(str(args.output))
