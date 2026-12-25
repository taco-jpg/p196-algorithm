#!/usr/bin/env python3
import copy, json, unittest
import export_original as E

def fixture():
    run = {"id": 51689808630, "head_sha": "459db7afa313ae4810012b8710318c2fafaac423",
           "head_branch": "research/direct196-a-publish-runtime6-5c8c105226cc",
           "workflow_id": 467281354, "run_attempt": 1, "event": "push",
           "status": "pending", "conclusion": None}
    after = dict(run, status="completed", conclusion="cancelled")
    values = {"receipt.json": E.EXPECTED, "before.run.original.json": run,
              "before.jobs.original.json": {"total_count": 0, "jobs": []},
              "after_0.run.original.json": after,
              "after_0.jobs.original.json": {"total_count": 0, "jobs": []}}
    data = {k: json.dumps(v).encode() for k, v in values.items()}
    data["cancel_response.original"] = b""
    return data

class ReceiptIntegrity(unittest.TestCase):
    def test_complete_original_shape(self):
        E.validate_members(fixture())

    def test_changed_receipt(self):
        data = fixture()
        value = dict(E.EXPECTED, cancel_requests=2)
        data["receipt.json"] = json.dumps(value).encode()
        with self.assertRaises(ValueError):
            E.validate_members(data)

    def test_job_or_wrong_source(self):
        for key, change in (("before.jobs.original.json", {"total_count": 1, "jobs": [{}]}),
                            ("after_0.run.original.json", {"head_sha": "0" * 40})):
            with self.subTest(key=key):
                data = fixture()
                value = json.loads(data[key]); value.update(change)
                data[key] = json.dumps(value).encode()
                with self.assertRaises(ValueError):
                    E.validate_members(data)

    def test_incomplete_or_extra_observation(self):
        data = fixture()
        del data["after_0.jobs.original.json"]
        with self.assertRaises((ValueError, KeyError)):
            E.validate_members(data)
        data = fixture(); data["unrelated.json"] = b"{}"
        with self.assertRaises(ValueError):
            E.validate_members(data)

    def test_unconfirmed_or_noncontiguous_after(self):
        data = fixture()
        value = json.loads(data["after_0.run.original.json"])
        value.update(status="pending", conclusion=None)
        data["after_0.run.original.json"] = json.dumps(value).encode()
        with self.assertRaises(ValueError):
            E.validate_members(data)
        data = fixture()
        data["after_1.run.original.json"] = data.pop("after_0.run.original.json")
        data["after_1.jobs.original.json"] = data.pop("after_0.jobs.original.json")
        with self.assertRaises(ValueError):
            E.validate_members(data)

if __name__ == "__main__":
    unittest.main()
