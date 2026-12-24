#!/usr/bin/env python3
"""Small rejection fixtures for original-record provenance; no Lean or network."""
import copy, hashlib, io, unittest, zipfile
from prepare import acceptance_source, replay_key_from_archive

class ProvenanceTests(unittest.TestCase):
    def setUp(self):
        self.name = "P196.Example"
        self.row = {"module": self.name, "source_matches_report": True,
            "source_sha256": "s", "olean_sha256": "o", "computed_kernel_key": "k",
            "files": [{"path": "lean/P196/Example.trace", "sha256": "t", "bytes": 1}]}
        self.pin = {"source_sha256": "s", "object_sha256": "o",
                    "trace_sha256": "t", "kernel_key": "k"}
        self.policy = {"prior_acceptance": {"module_bindings": {self.name: self.pin}}}
        self.report = {"source_modules_sha256": {self.name: "s"},
            "phases": {"kernel_replay": {"accepted_module_keys": {self.name: "k"}}}}

    def test_native_ledger_exact(self):
        p = {"prior_acceptance": {"module_bindings": {}}}
        self.assertEqual(acceptance_source(self.name, self.row, {self.name:"k"}, self.report, p),
                         "original_history_native_ledger")

    def test_unknown_absence_rejected(self):
        p = {"prior_acceptance": {"module_bindings": {}}}
        with self.assertRaises(ValueError):
            acceptance_source(self.name, self.row, {}, self.report, p)

    def test_native_mismatch_rejected(self):
        p = {"prior_acceptance": {"module_bindings": {}}}
        with self.assertRaises(ValueError):
            acceptance_source(self.name, self.row, {self.name:"other"}, self.report, p)

    def test_exact_prior_report(self):
        self.assertEqual(acceptance_source(self.name, self.row, {}, self.report, self.policy),
                         "original_Gate12_official_report")

    def test_prior_cannot_override_present_ledger(self):
        for key in ("k", "other"):
            with self.subTest(key=key), self.assertRaises(ValueError):
                acceptance_source(self.name, self.row, {self.name:key}, self.report, self.policy)

    def test_each_declared_binding_is_checked(self):
        for field in self.pin:
            p = copy.deepcopy(self.policy)
            p["prior_acceptance"]["module_bindings"][self.name][field] = "changed"
            with self.subTest(field=field), self.assertRaises(ValueError):
                acceptance_source(self.name, self.row, {}, self.report, p)

    def test_prior_report_source_and_key_are_checked(self):
        for field in ("source", "key"):
            r = copy.deepcopy(self.report)
            if field == "source":
                r["source_modules_sha256"][self.name] = "changed"
            else:
                r["phases"]["kernel_replay"]["accepted_module_keys"][self.name] = "changed"
            with self.subTest(field=field), self.assertRaises(ValueError):
                acceptance_source(self.name, self.row, {}, r, self.policy)

    def test_current_report_source_must_match(self):
        r = copy.deepcopy(self.row)
        r["source_matches_report"] = False
        with self.assertRaises(ValueError):
            acceptance_source(self.name, r, {}, self.report, self.policy)

    def archive_case(self, altered=None, toolchain="lean-test"):
        original = {".olean": b"original-object", ".trace": b"original-trace"}
        row = {"module": self.name, "files": [],
               "computed_kernel_key": hashlib.sha256(b"lean-test"+original[".olean"]+original[".trace"]).hexdigest()}
        mem = io.BytesIO()
        with zipfile.ZipFile(mem, "w") as z:
            for ext, data in original.items():
                path = "lean/P196/Example"+ext
                row["files"].append({"path":path,"bytes":len(data),
                                      "sha256":hashlib.sha256(data).hexdigest()})
                z.writestr(path, data if altered != ext else b"changed")
        with zipfile.ZipFile(io.BytesIO(mem.getvalue())) as z:
            return replay_key_from_archive(z, row, toolchain), row["computed_kernel_key"]

    def test_protected_replay_key_exact_sequence(self):
        got, wanted = self.archive_case()
        self.assertEqual(got, wanted)

    def test_changed_object_rejected(self):
        with self.assertRaises(ValueError):
            self.archive_case(".olean")

    def test_changed_trace_rejected(self):
        with self.assertRaises(ValueError):
            self.archive_case(".trace")

    def test_changed_toolchain_rejected(self):
        with self.assertRaises(ValueError):
            self.archive_case(toolchain="other")

if __name__ == "__main__":
    unittest.main(verbosity=2)
