"""Check exact frozen manifest inputs retained at the reviewed pre-move snapshot.

This is an explicit row-by-row historical binding, never a current Lean build
receipt or a fallback for arbitrary missing paths.
"""
import json
import posixpath
from audit_relocated_lean_sources import RelocatedLeanAudit, identity, require

BINDINGS = 'docs/audit/history/subject_organization_snapshot_bindings.json'
CURRENT_BINDINGS = 'docs/audit/history/manifest-inputs/pre-organization-source-bindings.json'
BINDINGS_PIN = ('609c25cb9979bd1fcfec1e327aee75a4fcd770b3',
                '49b0151fd89d360320b190287f5a4ff485e7922caec0a30ff2319f227238c277', 440909)


def _bindings(root, audit):
    paths = [name for name in (BINDINGS, CURRENT_BINDINGS)
             if (root / name).exists() or (root / name).is_symlink()]
    require(len(paths) == 1, 'Historical binding input is missing or ambiguous')
    raw = audit.current_file(paths[0])
    require(identity(raw) == BINDINGS_PIN, 'Exact historical binding input differs')
    return json.loads(raw)

class HistoricalOrganizationAudit:
    def __init__(self, root):
        self.audit = RelocatedLeanAudit(root)
        self.root = root
        self.rows = None

    def inspect(self, row, expected, expected_bytes, expected_git_blob):
        if row['status'] not in {'missing', 'digest-mismatch', 'size-mismatch'}:
            return
        if self.rows is None:
            raw = _bindings(self.root, self.audit)
            require(raw['schema'] == 'p196-reviewed-historical-manifest-bindings-v1', 'Unknown historic binding schema')
            rows = {(r['manifest'], r['declared_path'], r['role']): r for r in raw['bindings']}
            require(len(rows) == len(raw['bindings']), 'Duplicate historic binding')
            # Publish the cache only after every loading check succeeds.
            self.snapshot, self.rows = raw['snapshot'], rows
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
