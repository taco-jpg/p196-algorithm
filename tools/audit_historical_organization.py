"""Exact frozen manifest inputs retained at reviewed pre-move Git snapshots.

This is explicit historical byte custody, never current proof acceptance.
"""
import json
import posixpath
from audit_relocated_lean_sources import RelocatedLeanAudit, identity, require

BINDINGS = 'docs/audit/history/subject_organization_snapshot_bindings.json'

class HistoricalOrganizationAudit:
    def __init__(self, root):
        self.audit = RelocatedLeanAudit(root)
        self.root = root
        self.rows = None

    def _load(self):
        if self.rows is None:
            raw = json.loads(self.audit.current_file(BINDINGS))
            require(raw['schema'] == 'p196-reviewed-historical-manifest-bindings-v1', 'Unknown historic binding schema')
            self.snapshot = raw['snapshot']
            self.rows = {(r['manifest'], r['declared_path'], r['role']): r for r in raw['bindings']}
            require(len(self.rows) == len(raw['bindings']), 'Duplicate historic binding')

    def _bound(self, manifest, declared, role, path, expected, expected_bytes, expected_git_blob):
        self._load()
        binding = self.rows.get((manifest, declared, role))
        if binding is None:
            return None
        require(expected or expected_git_blob, 'Manifest does not declare exact expected digest')
        self.audit.retained_ancestor(self.snapshot)
        current_manifest = self.audit.current_file(manifest)
        old_manifest = self.audit.source(self.snapshot, binding.get("snapshot_manifest_path", manifest))
        require(current_manifest == old_manifest and identity(current_manifest)[1] == binding['manifest_sha256'], 'Frozen manifest changed')
        require(posixpath.normpath(path) == binding.get('current_path', binding['snapshot_path']), 'Original resolved path differs')
        raw = self.audit.source(self.snapshot, binding['snapshot_path'])
        blob, sha, length = identity(raw)
        require((blob, sha, length) == (binding['git_blob'], binding['sha256'], binding['bytes']), 'Historical binding bytes differ')
        require((expected is None or expected == sha) and (expected_git_blob is None or expected_git_blob == blob) and (expected_bytes is None or expected_bytes == length), 'Original declared evidence differs')
        return raw

    def source_snapshot(self, manifest, declared, role, path, expected, expected_bytes, expected_git_blob):
        """An exact old pin for the relocated-Lean verifier, not its replacement."""
        try:
            if self._bound(manifest, declared, role, path, expected, expected_bytes, expected_git_blob) is not None:
                return self.snapshot
        except (ValueError, OSError, KeyError, TypeError):
            return None
        return None

    def bound_bytes(self, manifest, declared, role, path, expected, expected_bytes, expected_git_blob):
        """Historical original source for a strict existing in-memory port check."""
        try:
            return self._bound(manifest, declared, role, path, expected, expected_bytes, expected_git_blob)
        except (ValueError, OSError, KeyError, TypeError):
            return None

    def inspect(self, row, expected, expected_bytes, expected_git_blob):
        if row['status'] not in {'missing', 'digest-mismatch', 'size-mismatch'}:
            return
        try:
            raw = self._bound(row['manifest'], row['declared_path'], row['role'],
                              row['resolved_path'], expected, expected_bytes, expected_git_blob)
            if raw is None:
                return
            blob, sha, length = identity(raw)
            row.update(status='verified-historical-git', snapshot_commit=self.snapshot,
                       snapshot_path=self.rows[(row['manifest'], row['declared_path'], row['role'])]['snapshot_path'], snapshot_bytes=length,
                       snapshot_sha256=sha, snapshot_git_blob_sha1=blob, historical_organization_binding=True,
                       expected_sha256=expected, expected_bytes=expected_bytes,
                       detail='Exact unchanged original manifest and prior Git source checked; no current-source compilation or replay claim.')
        except (ValueError, OSError, KeyError, TypeError) as exc:
            row['detail'] = 'Exact historical organization binding failed: ' + str(exc)
