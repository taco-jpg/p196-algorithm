import hashlib, json, os, subprocess, tempfile, tomllib, unittest
from pathlib import Path
import archive_serial_profile as profile
import archive_k7c003_diagnostic as diagnostic

class SerialProfileTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory()
        self.root=Path(self.temp.name)
        self.work=self.root/"work"; (self.work/"lean").mkdir(parents=True)
        self.original=b'name = "p196"\nversion = "1.0.0"\ndefaultTargets = ["P196"]\n\n[[lean_lib]]\nname = "P196"\nglobs = ["P196.+"]\n'
        self.assertEqual(profile.digest(self.original),profile.ORIGINAL_LAKEFILE_SHA256)
        (self.work/"lean/lakefile.toml").write_bytes(self.original)
        (self.work/"archive-preparation.json").write_text(json.dumps({"input_fingerprint":"a"*64,"selected_packages":["K7C003"]}))
        self.realbin=self.root/"real"; self.realbin.mkdir()
        lake=self.realbin/"lake"
        lake.write_text("#!/usr/bin/env python3\nimport json,os,sys,time\nos.write(1,b'\\x00\\xff'+json.dumps(sys.argv[1:]).encode())\nos.write(2,b'\\xfeORIGINAL_ERROR\\n')\ntime.sleep(0.25)\nsys.exit(7 if 'fail' in sys.argv else 0)\n")
        lake.chmod(0o755)
        self.original_env=dict(os.environ,PATH=str(self.realbin)+os.pathsep+os.environ.get("PATH",""))
        self.diag=self.root/"diagnostics"
        self.env,self.receipt=profile.prepare_serial_profile(self.work,self.diag,self.original_env)
    def tearDown(self): self.temp.cleanup()
    def run_lake(self,args,cwd=None,env=None):
        return subprocess.run(["lake",*args],cwd=cwd or self.work/"lean",env=env or self.env,capture_output=True)
    def calls(self):
        return [json.loads(p.read_text()) for p in (self.diag/"serial-profile/calls").glob("*.json")]
    def test_exact_one_option_and_original_roots_unchanged(self):
        path=self.work/"lean"/profile.PROFILE_NAME
        data=tomllib.loads(path.read_text())
        self.assertEqual(data.pop("weakLeanArgs"),["-DElab.async=false"])
        self.assertEqual(data,tomllib.loads(self.original.decode()))
        self.assertEqual((self.work/"lean/lakefile.toml").read_bytes(),self.original)
        self.assertEqual(self.receipt["profile_sha256"],profile.digest(path.read_bytes()))
        self.assertFalse(self.receipt["kernel_checking_disabled"])
    def test_selected_build_changes_only_config_selection(self):
        result=self.run_lake(["build","P196.A"])
        self.assertEqual(result.returncode,0)
        self.assertEqual(json.loads(result.stdout[2:]),["-f",profile.PROFILE_NAME,"build","P196.A"])
        self.assertEqual(result.stderr,b"\xfeORIGINAL_ERROR\n")
        self.assertTrue(self.calls()[0]["profile_applied"])
    def test_env_and_other_project_build_forward_unchanged(self):
        result=self.run_lake(["env","lean","--version"])
        self.assertEqual(json.loads(result.stdout[2:]),["env","lean","--version"])
        other=self.root/"lean4checker"; other.mkdir()
        result=self.run_lake(["build"],cwd=other)
        self.assertEqual(json.loads(result.stdout[2:]),["build"])
        self.assertTrue(all(not c["profile_applied"] for c in self.calls()))
    def test_failed_child_status_and_binary_streams_survive_observer(self):
        observer=diagnostic.observer_environment(self.root/"observer",self.env)
        result=self.run_lake(["build","fail"],env=observer)
        self.assertEqual(result.returncode,7)
        self.assertEqual(result.stderr,b"\xfeORIGINAL_ERROR\n")
        call=next((self.root/"observer/calls").iterdir())
        self.assertEqual((call/"stdout.bin").read_bytes(),result.stdout)
        self.assertEqual((call/"stderr.bin").read_bytes(),result.stderr)
        metadata=json.loads((call/"invocation.json").read_text())
        self.assertEqual(metadata["return_code"],7)
        self.assertEqual(metadata["argv"],["lake","build","fail"])
        rows=[json.loads(line) for line in (call/"resource-samples.jsonl").read_text().splitlines()]
        self.assertTrue(any(p.get("cmdline") for row in rows for p in row["processes"]))
    def test_profile_tampering_stops_before_real_lake(self):
        p=self.work/"lean"/profile.PROFILE_NAME; p.write_bytes(p.read_bytes()+b"#changed\n")
        result=self.run_lake(["build"])
        self.assertNotEqual(result.returncode,0)
        self.assertEqual(result.stdout,b"")
        self.assertIn(b"profile input changed",result.stderr)
    def test_preparation_tampering_stops_before_real_lake(self):
        p=self.work/"archive-preparation.json"; p.write_bytes(p.read_bytes()+b" ")
        result=self.run_lake(["build"])
        self.assertNotEqual(result.returncode,0)
        self.assertEqual(result.stdout,b"")
    def test_original_config_tampering_and_repeat_are_rejected(self):
        with self.assertRaises(FileExistsError):
            profile.prepare_serial_profile(self.work,self.diag,self.original_env)
        (self.work/"lean/lakefile.toml").write_bytes(self.original+b"#changed\n")
        with self.assertRaisesRegex(ValueError,"exact original"):
            profile.prepare_serial_profile(self.work,self.root/"other",self.original_env)
    def test_resource_sample_has_process_identity(self):
        sample=diagnostic.resource_snapshot(os.getpid())
        current=next(x for x in sample["processes"] if x["pid"]==os.getpid())
        self.assertTrue(current["cmdline"])
        self.assertEqual(current["cmdline_sha256"],hashlib.sha256(Path("/proc/self/cmdline").read_bytes()).hexdigest())

if __name__=="__main__": unittest.main(verbosity=2)

