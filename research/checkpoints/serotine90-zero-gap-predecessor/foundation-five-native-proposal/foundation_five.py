#!/usr/bin/env python3
"""Five-target proposal library; only the authenticated host can invoke this component."""
from pathlib import Path
import os
import re
import resource
import time

def make_gate(g, package_root):
    class FoundationFive(g.StandaloneGate):
        def remaining(self):
            left, cpu = super().remaining()
            prior = self.binding["prior_native_debits"]
            used = resource.getrusage(resource.RUSAGE_CHILDREN)
            spent = used.ru_utime + used.ru_stime - self.cpu_start.ru_utime - self.cpu_start.ru_stime
            caps = self.scope["native_group_caps"]
            left = min(left, caps["wall_seconds"]-prior["wall_seconds"]-(time.monotonic()-self.started))
            cpu = min(cpu, caps["cpu_seconds"]-prior["cpu_seconds"]-spent)
            g.require(left > 0 and cpu >= 1, "Recorded group budget exhausted")
            return left, cpu

        def prepare(self):
            s, b = self.scope, self.binding
            g.require(b["schema"] == "p196-foundation-five-current-binding-v1"
                      and b["state"] == "ROOT_AUTHORIZED_EXACT_FIVE", "Inactive component")
            g.require(s["counts"] == {
                "new_modules":5,"public_endpoints":6,"full_arguments":30,"native_stages":15,
                "compiler_observations":2,"accepted_dependency_compiles":0,
                "accepted_dependency_replays":0,"initial_objects":1,"initial_context_files":12,
                "final_objects":6,"final_context_files":17}, "Changed five-target scope")
            g.require(s["foundation"]["module"] == "P196.Foundations.LychrelDigitSums",
                      "Canonical admitted module required")
            self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)
            g.write_new(self.evidence/"runtime-manifest.original.json", runtime_raw, True)
            carrier = Path(b["whole_current_carrier_custody"])
            self.carrier_path = g.regular_path(g.root_directory(str(carrier.parent)), carrier.name)
            self.carrier_record = g.file_record(self.carrier_path, s["limits"]["carrier_max_bytes"])
            g.require_identity(self.carrier_record, b["current_carrier_record"], "whole carrier")
            copy_raw = g.read_pinned(self.inputs, "foundation-copy.original.json",
                b["foundation_copy_receipt_record"], s["limits"]["foundation_copy_receipt_bytes"],
                self.protected_inputs)
            copy = g.load_json(copy_raw, "current copy")
            g.require(set(copy) == set(s["foundation_copy_contract"]["required_fields"])
                      and copy["schema"] == "p196-foundation-five-foundation-copy-v1"
                      and copy["status"] == "AUTHENTICATED_CURRENT_CARRIER_EXACT_FOUNDATION_SOURCE_OBJECT_COPY",
                      "Exact current Foundation copy receipt required")
            for key in ("source_commit","base_commit","run_id","job_id","attempt",
                        "root_input_review","current_host_source_review"):
                g.require(copy[key] == b[key], "Current copy identity differs: "+key)
            g.require(copy["copied_files"] == s["foundation_context"]
                      and copy["foundation_authority"] == s["foundation_authority"]["record"]
                      and copy["current_carrier_fully_authenticated"] is True
                      and copy["current_context_fully_authenticated"] is True
                      and copy["current_runtime_fully_authenticated"] is True
                      and copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2
                      and copy["native_acceptance_claimed"] is False, "Copy-only boundary differs")
            for key in ("other_parent_project_objects_installed","accepted_dependency_compiles",
                        "accepted_dependency_replays","accepted_dependency_audits",
                        "native_processes_by_reader","historical_archive_endpoint_requests",
                        "historical_archive_extractions","current_native_prior_attempts"):
                g.require(copy[key] == 0, "Accepted dependency work or prior attempt is forbidden")
            g.require_identity(copy["current_carrier_record"], b["current_carrier_record"], "copy carrier")
            g.require_identity(copy["current_runtime_archive_record"], s["exact_runtime_zip_record"], "copy runtime")
            g.require(copy["runtime_manifest_sha256"] == s["runtime"]["manifest_sha256"]
                      and copy["runtime_regular_file_count"] == 4672, "Runtime-copy binding differs")
            expected = {"foundation-copy.original.json"}
            expected.update("foundation-context/"+p for p in s["foundation_context"])
            actual = set()
            for directory, dirs, names in os.walk(self.inputs, followlinks=False):
                for name in dirs+names:
                    path = Path(directory)/name
                    g.require(not path.is_symlink(), "Input symlink")
                    if path.is_file():
                        actual.add(path.relative_to(self.inputs).as_posix())
            g.require(actual == expected, "Unexpected direct input")
            g.write_new(self.evidence/"foundation-copy.original.json", copy_raw, True)
            for relative, expected_record in s["foundation_context"].items():
                raw = g.read_pinned(self.inputs, "foundation-context/"+relative,
                    expected_record, expected_record["bytes"], self.protected_inputs)
                record = self.install(relative, raw)
                if relative.endswith(".olean"):
                    self.objects[s["foundation"]["module"]] = record
                else:
                    self.context_fixed[relative] = record
            self.parent_snapshot = self.context_snapshot()
            for row in s["targets"]:
                source = g.read_pinned(package_root, row["source"]["path"], row["source"],
                    row["source"]["bytes"], self.protected_inputs)
                audit = g.read_pinned(package_root, row["audit"]["path"], row["audit"],
                    row["audit"]["bytes"], self.protected_inputs)
                st, at = source.decode("utf-8"), audit.decode("utf-8")
                g.require(re.findall(r"(?m)^import (\S+)$", st) == ["P196.Foundations.LychrelDigitSums"]
                          and re.findall(r"(?m)^import (\S+)$", at) == [row["module"]],
                          "Wrong exact canonical dependency")
                g.require(re.findall(r"(?m)^#print axioms (\S+)$", st) == row["source_query_tokens"]
                          and re.findall(r"(?m)^#print axioms (\S+)$", at) == row["audit_query_tokens"],
                          "Missing exact endpoint queries")
                for statement in row["full_statements"]:
                    g.require(st.count(statement["public_header"]+" := by") == 1
                              and at.count(statement["full_audit_block"]) == 1,
                              "Full public statement or unspecialized audit differs")
                g.require(not re.search(r"(?m)^\s*(?:axiom|unsafe)\b", st)
                          and not re.search(r"\b(?:sorry|admit)\b", st+at), "Forbidden proof escape")
                self.context_fixed[row["context_source"]] = self.install(row["context_source"], source)
                self.context_fixed[row["context_audit"]] = self.install(row["context_audit"], audit)
            initial = self.context_snapshot()
            g.require(len(initial) == 12 and len(self.objects) == 1, "Wrong initial context")
            self.protected_unchanged(full=True)
            g.write_json(self.evidence/"initial-context.json", initial)
            self.status = "READY_EXACT_FIVE_NO_ANCESTOR_REBUILD"

        def run(self):
            self.prepare()
            self.compiler_observation("before-native")
            number = 0
            for row in self.scope["targets"]:
                observations = {}
                for kind in ("compile","replay","audit"):
                    number += 1
                    observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")
                g.require(observations["compile"] == observations["audit"],
                          "Source and full-audit axioms differ")
                self.accepted[row["module"]] = {
                    "status":"WORKER_TRIPLE_PASS_ROOT_ADMISSION_PENDING",
                    "source":row["source"],"object":self.objects[row["module"]],
                    "full_statements":row["full_statements"],"observed_axioms":observations["audit"]}
            self.compiler_observation("after-native")
            self.protected_unchanged(full=True)
            final = self.context_snapshot()
            g.require(len(self.accepted) == 5 and len(self.objects) == 6 and len(final) == 17
                      and len(self.stage_records) == 15
                      and all(x["status"] == "PASS" for x in self.stage_records), "Incomplete exact five triples")
            g.write_json(self.evidence/"final-context.json", final)
            self.status = "FIVE_TRIPLES_COMPLETE_ROOT_ADMISSION_PENDING"

        def close_receipt(self, failure):
            used = resource.getrusage(resource.RUSAGE_CHILDREN)
            g.write_json(self.evidence/"worker-result.json", {
                "schema":"p196-foundation-five-worker-result-v1",
                "status":self.status if failure is None else "FAILED_NO_FULL_FIVE_ACCEPTANCE",
                "failure":failure,"binding":self.binding,"scope_counts":self.scope["counts"],
                "prior_native_debits":self.binding["prior_native_debits"],
                "elapsed_wall_seconds":time.monotonic()-self.started,
                "child_cpu_seconds":used.ru_utime+used.ru_stime-self.cpu_start.ru_utime-self.cpu_start.ru_stime,
                "stages":self.stage_records,"compiler_observations":self.compiler_records,
                "completed_modules":self.accepted,"root_admission":False,
                "accepted_dependency_compiles":0,"accepted_dependency_replays":0,
                "provider_requests_by_component":0,"ledger_written":False})
    return FoundationFive
