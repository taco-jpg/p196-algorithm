"""Check exact frozen manifest inputs retained at the reviewed pre-move snapshot.

This is an explicit row-by-row historical binding, never a current Lean build
receipt or a fallback for arbitrary missing paths.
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

    def inspect(self, row, expected, expected_bytes, expected_git_blob):
        if row['status'] not in {'missing', 'digest-mismatch', 'size-mismatch'}:
            return
        if self.rows is None:
            bindings = self.root / BINDINGS
            if not bindings.exists() and not bindings.is_symlink():
                # With no reviewed binding, retain the original audit failure.
                self.rows = {}
                return
            raw = json.loads(self.audit.current_file(BINDINGS))
            require(raw['schema'] == 'p196-reviewed-historical-manifest-bindings-v1', 'Unknown historic binding schema')
            self.snapshot = raw['snapshot']
            self.rows = {(r['manifest'], r['declared_path'], r['role']): r for r in raw['bindings']}
            require(len(self.rows) == len(raw['bindings']), 'Duplicate historic binding')
        k = (row['manifest'], row['declared_path'], row['role'])
        binding = self.rows.get(k)
        if binding is None:
            return
        try:
            require(expected or expected_git_blob, 'Manifest does not declare exact expected digest')
            self.audit.retained_ancestor(self.snapshot)
            manifest = self.audit.current_file(k[0])
            old_manifest = self.audit.source(self.snapshot, k[0])
            require(manifest == old_manifest and identity(manifest)[1] == binding['manifest_sha256'], 'Frozen manifest changed')
            path = binding['snapshot_path']
            require(posixpath.normpath(row['resolved_path']) == path, 'Original resolved path differs')
            old = self.audit.source(self.snapshot, path)
            blob, sha, length = identity(old)
            require((blob, sha, length) == (binding['git_blob'], binding['sha256'], binding['bytes']), 'Historical binding bytes differ')
            require((expected is None or expected == sha) and (expected_git_blob is None or expected_git_blob == blob) and (expected_bytes is None or expected_bytes == length), 'Original declared evidence differs')
            row.update(status='verified-historical-git', snapshot_commit=self.snapshot,
                       snapshot_path=path, snapshot_bytes=length, snapshot_sha256=sha,
                       snapshot_git_blob_sha1=blob, historical_organization_binding=True,
                       expected_sha256=expected, expected_bytes=expected_bytes,
                       detail='Exact unchanged original manifest and prior Git source checked; no current-source compilation or replay claim.')
        except (ValueError, OSError, KeyError) as exc:
            row['detail'] = 'Exact historical organization binding failed: ' + str(exc)
