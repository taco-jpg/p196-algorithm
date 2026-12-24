#!/usr/bin/env python3
"""Regression tests for joining the existing external citation receipts."""
import json
from pathlib import Path
import tempfile
import unittest

import reference_audit_support as support


class RecordedCitationTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)

    def put(self, path, value):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(json.dumps(value))
        return target

    def read(self):
        return support.load_online_checks(self.root)

    def test_absent_receipts_are_empty(self):
        self.assertEqual(self.read(), {})

    def test_upstream_list_keeps_original_date(self):
        self.put("docs/audit/external_link_checks.json", {"checked_date": "2026-12-23", "checks": [
            {"url": "https://example.org/paper", "status": "retrieved"}]})
        self.assertEqual(self.read()["https://example.org/paper"]["checked_date"], "2026-12-23")

    def test_canonical_list_retains_per_record_date_and_prior_github_check(self):
        url = "https://github.com/example/project/issues/1"
        self.put("docs/GITHUB_REFERENCE_AUDIT.json", {"audit_date": "2026-12-23", "references": [
            {"url": url, "status": "found"}]})
        self.put("docs/audit/external_citations.json", {"checked_on": "2026-12-23", "checks": [
            {"url": url, "status": "resolved", "checked_date": "2026-12-24"}]})
        row = self.read()[url]
        self.assertEqual((row["status"], row["checked_date"]), ("resolved", "2026-12-24"))
        self.assertEqual(row["earlier_check"]["status"], "found")
        self.assertEqual(row["earlier_check"]["checked_date"], "2026-12-23")

    def test_expanded_historical_map_accepts_explicit_and_implied_url(self):
        self.put("docs/audit/external_citations.json", {"checked_on": "2026-12-23", "checks": {
            "https://example.org/a": {"status": "reachable"},
            "https://example.org/b": {"url": "https://example.org/b", "status": "blocked_or_unresolved"}}})
        result = self.read()
        self.assertEqual(set(result), {"https://example.org/a", "https://example.org/b"})
        self.assertEqual(result["https://example.org/b"]["status"], "blocked_or_unresolved")

    def test_pdf_html_redirect_remains_distinct(self):
        url = "https://example.org/paper.pdf"
        self.put("docs/audit/external_citations.json", {"checked_on": "2026-12-23", "checks": [
            {"url": url, "status": 200, "content_type": "text/html"}]})
        self.assertEqual(self.read()[url]["status"], "redirect-is-not-cited-pdf")

    def test_real_pdf_200_is_not_reclassified(self):
        url = "https://example.org/paper.pdf"
        self.put("docs/audit/external_citations.json", {"checks": [
            {"url": url, "status": 200, "content_type": "application/pdf"}]})
        self.assertEqual(self.read()[url]["status"], 200)

    def test_403_is_not_inferred_missing_or_reachable(self):
        url = "https://example.org/restricted"
        self.put("docs/audit/external_citations.json", {"checks": [
            {"url": url, "error": "HTTP Error 403: Forbidden"}]})
        self.assertEqual(self.read()[url]["status"], "HTTP Error 403: Forbidden")

    def test_transport_hint_preserves_semantics_despite_nested_root_404(self):
        url = "https://fonts.gstatic.com"
        self.put("docs/audit/external_citations.json", {"checks": [
            {"url": url, "status": "resource-origin", "http_probe": {"status": 404}}]})
        self.assertEqual(self.read()[url]["status"], "resource-origin")

    def test_supplemental_github_date_is_retained(self):
        url = "https://github.com/example/project/commit/abc"
        self.put("docs/GITHUB_REFERENCE_AUDIT.json", {"audit_date": "2026-12-23", "references": [
            {"url": url, "status": "found", "supplemental_audit_date": "2026-12-24"}]})
        self.assertEqual(self.read()[url]["checked_date"], "2026-12-24")

    def test_join_never_modifies_receipt_files(self):
        target = self.put("docs/audit/external_citations.json", {"checked_on": "2026-12-23", "checks": [
            {"url": "https://example.org/paper", "status": "reachable"}]})
        before = target.read_bytes()
        self.read()
        self.assertEqual(target.read_bytes(), before)


if __name__ == "__main__":
    unittest.main()
