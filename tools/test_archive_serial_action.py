"""Exercise the actual composite-action command with synthetic tools only."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
ACTION = ROOT / ".github/actions/verify-archive/action.yml"


def verification_script():
    lines = ACTION.read_text().splitlines()
    start = next(i for i, line in enumerate(lines) if line == "      id: verify")
    stop = next(i for i in range(start + 1, len(lines)) if lines[i].startswith("    - name:"))
    run = next(i for i in range(start, stop) if lines[i] == "      run: |")
    body = lines[run + 1:stop]
    if any(line and not line.startswith("        ") for line in body):
        raise AssertionError("Unexpected composite run-block indentation")
    return "\n".join(line[8:] if line else "" for line in body) + "\n"


class ArchiveSerialActionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        root = Path(self.temp.name)
        self.repo = root / "repository"
        self.work = root / "package"
        (self.repo / "tools").mkdir(parents=True)
        (self.work / "lean/P196").mkdir(parents=True)
        shutil.copyfile(ROOT / "tools/archive_serial_profile.py",
                        self.repo / "tools/archive_serial_profile.py")
        self.original = (b'name = "p196"\nversion = "1.0.0"\n'
                         b'defaultTargets = ["P196"]\n\n[[lean_lib]]\n'
                         b'name = "P196"\nglobs = ["P196.+"]\n')
        (self.work / "lean/lakefile.toml").write_bytes(self.original)
        self.preparation = json.dumps(
            {"input_fingerprint": "a" * 64, "selected_packages": ["K7C003"]}
        ).encode()
        (self.work / "archive-preparation.json").write_bytes(self.preparation)
        (self.work / "lean/P196/Fixture.lean").write_bytes(b"-- immutable fixture\n")
        realbin = root / "real-bin"
        realbin.mkdir()
        lake = realbin / "lake"
        lake.write_text(
            "#!/usr/bin/env python3\n"
            "import json,os,sys\n"
            "with open(os.environ['FIXTURE_LAKE_LOG'],'a') as out:\n"
            " json.dump({'args':sys.argv[1:],'cwd':os.getcwd()},out);out.write('\\n')\n"
        )
        lake.chmod(0o755)
        (self.repo / "tools/verify_archive.py").write_text(
            "import json,os,subprocess,sys\n"
            "from pathlib import Path\n"
            "work=Path(os.environ['ARCHIVE_WORK_DIR'])\n"
            "(work/'invocation.json').write_text(json.dumps(sys.argv[1:]))\n"
            "subprocess.run(['lake','build','P196.Fixture'],cwd=work/'lean',check=True)\n"
            "subprocess.run(['lake','env','lean','--version'],cwd=work/'lean',check=True)\n"
            "raise SystemExit(int(os.environ['FIXTURE_EXIT']))\n"
        )
        self.env = dict(os.environ,
            PATH=str(realbin) + os.pathsep + os.environ.get("PATH", ""),
            ARCHIVE_PACKAGE="K7C003", ARCHIVE_WORK_DIR=str(self.work),
            FIXTURE_LAKE_LOG=str(self.work / "lake-calls.jsonl"))
        self.expected_args = [
            "--package", "K7C003", "--work-dir", str(self.work),
            "--resume", "--memory-gib", "16", "--threads", "1",
            "--timeout-seconds", "19200",
            "--report-json", str(self.work / "verification.json"),
            "--receipt-json", str(self.work / "receipt.json")]

    def tearDown(self):
        self.temp.cleanup()

    def run_action(self, status):
        return subprocess.run(
            ["bash", "-e", "-c", verification_script()], cwd=self.repo,
            env=dict(self.env, FIXTURE_EXIT=str(status)), capture_output=True)

    def check_retained_inputs_and_profile(self):
        self.assertEqual((self.work / "lean/lakefile.toml").read_bytes(), self.original)
        self.assertEqual((self.work / "archive-preparation.json").read_bytes(),
                         self.preparation)
        self.assertEqual((self.work / "lean/P196/Fixture.lean").read_bytes(),
                         b"-- immutable fixture\n")
        profile_dir = self.work / "execution-profile/serial-profile"
        receipt = json.loads((profile_dir / "profile.json").read_text())
        profile = (self.work / "lean/lakefile.archive-serial.toml").read_bytes()
        self.assertEqual(receipt["profile_sha256"], hashlib.sha256(profile).hexdigest())
        self.assertEqual(receipt["input_fingerprint"], "a" * 64)
        self.assertTrue(receipt["canonical_acceptance_unchanged"])
        self.assertFalse(receipt["kernel_checking_disabled"])
        self.assertEqual(json.loads((self.work / "invocation.json").read_text()),
                         self.expected_args)
        calls = [json.loads(p.read_text()) for p in (profile_dir / "calls").glob("*.json")]
        self.assertEqual(len(calls), 2)
        by_command = {c["requested_argv"][1]: c for c in calls}
        self.assertEqual(by_command["build"]["delegated_argv"],
                         ["lake", "-f", "lakefile.archive-serial.toml", "build", "P196.Fixture"])
        self.assertEqual(by_command["env"]["delegated_argv"],
                         ["lake", "env", "lean", "--version"])
        self.assertTrue(by_command["build"]["profile_applied"])
        self.assertFalse(by_command["env"]["profile_applied"])
        action = ACTION.read_text()
        upload = action[action.index("    - name: Preserve verification receipts even on failure"):
                        action.index("    - name: Save matching progress")]
        self.assertIn("if: always() && steps.prepare.outcome == 'success'", upload)
        for suffix in ["archive-preparation.json", "verification.json", "verification.log",
                       "receipt.json", "runner-resources.json",
                       "execution-profile/serial-profile/", "lean/lakefile.archive-serial.toml"]:
            self.assertIn(" }}/" + suffix, upload)

    def test_action_runs_original_gate_and_retains_separate_profile(self):
        result = self.run_action(0)
        self.assertEqual(result.returncode, 0, result.stderr.decode(errors="replace"))
        self.check_retained_inputs_and_profile()

    def test_failed_original_gate_keeps_status_and_profile_evidence(self):
        result = self.run_action(23)
        self.assertEqual(result.returncode, 23, result.stderr.decode(errors="replace"))
        self.check_retained_inputs_and_profile()


if __name__ == "__main__":
    unittest.main()
