#!/usr/bin/env python3
"""Tiny graph/IO fixtures only; no P196 transition evaluator or saved query."""
from array import array
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "extract_certificate", Path(__file__).with_name("extract_certificate.py"))
M = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(M)


def graph(edges, codes=None, phases=None, roots=None, bulk=None):
    count = len(edges)
    offsets, targets = array("I", [0]), array("I")
    for row in edges:
        targets.extend(row)
        offsets.append(len(targets))
    return {"offsets": offsets, "targets": targets,
            "code": array("I", codes if codes is not None else [2 * 19 ** 3] * count),
            "phase": array("H", phases if phases is not None else [0] * count),
            "roots": roots if roots is not None else [0],
            "bulk_heads": bulk if bulk is not None else [0]}


def classify(g, period):
    c, sizes, reps = M.strongly_connected(g["offsets"], g["targets"])
    colors, records, failures = M.classify_components(g, c, sizes, reps, period)
    return c, sizes, colors, records, failures


class GraphFixtures(unittest.TestCase):
    def test_bad_two_cycle_blocked_at_odd_length(self):
        c, sizes, colors, records, failures = classify(graph([[1], [0]]), 3)
        self.assertEqual(list(sizes), [2])
        self.assertEqual(records[0]["divisor"], 2)
        self.assertEqual(records[0]["kind"], "period_blocked")
        self.assertEqual(set(colors), {0, 1})
        self.assertEqual(failures, [])

    def test_bad_two_cycle_not_excluded_at_even_length(self):
        _, _, _, records, failures = classify(graph([[1], [0]]), 4)
        self.assertEqual(records[0]["kind"], "unresolved")
        self.assertEqual(len(failures), 1)

    def test_coprime_cycles_give_no_false_period_exclusion(self):
        # Root0 lies on the explicit3-cycle0,1,2,0 and4-cycle0,3,4,5,0.
        g = graph([[1, 3], [2], [0], [4], [5], [0]])
        _, _, _, records, failures = classify(g, 684)
        self.assertEqual(records[0]["divisor"], 1)
        self.assertEqual(records[0]["kind"], "unresolved")
        self.assertEqual(len(failures), 1)

    def test_bulk_component_requires_no_period_exclusion(self):
        g = graph([[1], [0]], codes=[0, 0], phases=[0, 1], bulk=[0, 0])
        _, _, _, records, failures = classify(g, 684)
        self.assertEqual(records[0]["kind"], "bulk_head")
        self.assertEqual(failures, [])

    def test_downstream_bad_cycle_is_not_a_root_component(self):
        # The only root0 cannot return from the1,2-cycle.
        c, _, _, records, failures = classify(graph([[1], [2], [1]]), 684)
        self.assertLess(c[0], c[1])
        self.assertEqual(c[1], c[2])
        self.assertEqual(len(records), 1)
        self.assertEqual(records[0]["divisor"], 685)
        self.assertEqual(records[0]["kind"], "period_blocked")
        self.assertEqual(failures, [])

    def test_positive_self_loop_cannot_be_marked_acyclic(self):
        _, _, _, records, failures = classify(graph([[0]]), 684)
        self.assertEqual(records[0]["divisor"], 1)
        self.assertEqual(records[0]["internal_edges"], 1)
        self.assertEqual(len(failures), 1)

    def test_fresh_output_never_overwrites_prior_receipt(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "kept.json"
            target.write_bytes(b'{"preserved":true}\n')
            with self.assertRaises(ValueError):
                M.atomic_json(target, {"replacement": True})
            self.assertEqual(target.read_bytes(), b'{"preserved":true}\n')

    def test_disk_guard_fails_before_output_creation(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "blocked.json"
            with patch.object(M.shutil, "disk_usage",
                              return_value=type("Usage", (), {"free": 0})()):
                with self.assertRaises(ValueError):
                    M.atomic_json(target, {"data": True})
            self.assertFalse(target.exists())


if __name__ == "__main__":
    unittest.main()
