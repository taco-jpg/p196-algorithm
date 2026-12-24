# Immutable cloud checkpoint publisher

This package transports research snapshots only. It does not validate mathematical
claims, DRUP implications, solver liveness, or native-state serialization.

Run the included controls first:

    python publisher_controls.py --output /tmp/publisher-controls.json

The exact source passed all25 control cases in coordinated cloud run51549716597,
job159318495140. The source-bound receipt is preserved at commit
f3d9cab3e7e8e1ff1d311e990cf22844351e7506, under
research/checkpoints/4363-w20-cloud-progress/runs/51549716597-1/checkpoint-00001/receipts/publisher-controls.json.
SOURCE_STATUS.json records exact source hashes and the independent readback.
This reviewer did not repeat the controls. A new runtime must still run its own
mandatory prerequisites before any solver is allowed to continue.

## Worker interface

    python publish_checkpoint.py --repo CHECKOUT --snapshot-root SNAPSHOT_ROOT \
      --manifest IMMUTABLE_MANIFEST_JSON --expected-head absent --base-commit SOURCE_SHA

After a successful publication, pass its returned new_head as the next
--expected-head. The fixed remote branch is research/4363-w20-cloud-progress;
origin is the default remote. --scratch-root can select an existing directory
outside the source checkout and snapshot root.

Manifest fields are run_id, source_commit, optional bound metadata such as base
hashes/status/counters, and files. Each files entry contains source (absolute
path inside snapshot-root), destination (relative repository path), sha256, bytes.
Every destination must be inside
research/checkpoints/4363-w20-cloud-progress/runs/<run_id>/.
The publisher also commits the exact input manifest under that run's reserved
_publisher_manifests/<manifest-sha256>.json directory. Existing destinations
cannot be replaced.

Source files must be regular files reached without symlinks. Traversal, control
characters, .git components, duplicate destinations, invalid hashes/sizes, and
wrong run/branch destinations fail closed. Each source is hashed while copying
to private staging, checked for concurrent stat changes, copied into a detached
worktree, then checked again against the actual Git index blob. The private
worktree uses --no-checkout and a separate index, retaining the full parent tree
without checking out the large source tree.

Git uses the checkout's existing authentication. The program accepts no token,
looks up no token variable, and reads no credential file. Temporary per-command
hooks disable unrelated hooks. The push hook checks the actual advertised old
OID, exact destination ref, and exact new commit; the subsequent normal nonforce
push uses Git's remote ref transaction. The new commit must have the expected
head as its sole parent. There is no force-with-lease or force push.

Working files, HEAD, index, and configuration of the source checkout are not
changed. Normal Git object storage and temporary worktree registration necessarily
use its common Git directory. The owned temporary worktree is removed afterwards;
no unrelated worktree is pruned.

A successful JSON result returns status=PUBLISHED, new_head, manifest hash/path,
exact file inventory, and cleanup status. A failure after a push attempt can
include candidate_commit and push_attempted=true; inspect the remote and exact
manifest before deciding how to recover. The publisher never silently adopts a
changed remote head or retries with a different expected parent.

## Controls

The test package creates only owned temporary bare repositories. It covers first
and second publication, exact remote file/manifest bytes, preserved dirty source
files/HEAD/index/config, immutable destination rejection, wrong hashes/sizes,
traversal and symlink guards, remote divergence, a remote rewind inserted between
probe and push, actual Git attribute/index-byte behavior, checkpoint-parent
retrieval from a fresh shallow source clone, and explicit rejection of main.
No solver or proof replay is imported or executed. The receipt binds both source
hashes, Git/Python versions, and every completed case.
