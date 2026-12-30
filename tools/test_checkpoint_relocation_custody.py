"""Test the same exact source custody paths available to the checkpoint audit."""
import hashlib
from pathlib import Path
import tempfile
import unittest

from audit_historical_organization import HistoricalOrganizationAudit
from audit_relocated_lean_sources import RelocatedLeanAudit


def check_lean_receipt(root, manifest, target, digest, size, historical=None, role="transported-file", blob=None):
    relocated = RelocatedLeanAudit(root).inspect(manifest, target, digest, size, None, role, blob, historical)
    if relocated is not None:
        return relocated
    current = root / target
    row = {"manifest": manifest, "declared_path": historical or target, "resolved_path": target, "role": role}
    if current.is_file() and not current.is_symlink():
        raw = current.read_bytes()
        same = len(raw) == size and hashlib.sha256(raw).hexdigest() == digest
        if blob is not None:
            same = same and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == blob
        row["status"] = "verified" if same else "digest-mismatch"
    else:
        row["status"] = "missing"
    HistoricalOrganizationAudit(root).inspect(row, digest, size, blob)
    return row


class HistoricalOrganizationWithoutBindingsTests(unittest.TestCase):
    def test_no_optional_binding_keeps_missing_file_missing(self):
        with tempfile.TemporaryDirectory() as directory:
            row = {"status": "missing", "resolved_path": "reports/example.md"}
            HistoricalOrganizationAudit(Path(directory)).inspect(row, "a" * 64, 12, None)
            self.assertEqual(row, {"status": "missing", "resolved_path": "reports/example.md"})
