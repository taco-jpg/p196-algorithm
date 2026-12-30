# Prefix migration source history

`prefix-component.bundle` retains all six component commits from the original
4caa baseline through ad25e90, including the original 158-file relocation,
reader/generator repairs, exact inverse records, and both projected and actual
50-module comparison packets. It requires the original repository commit
`4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1` and its source objects.

The bundle was verified and imported into a separate bare repository where the
component tip was initially absent. All six commits, the exact source tree,
17,585 tree paths, and 16,958 unique blob objects were readable afterward.
The external baseline object store was read-only. No branch or source files
were changed by the import test.

In a repository containing the exact prerequisite, verify the SHA-256 in
`manifest.json`, then use `git bundle verify` and `git bundle unbundle` on this
file. Unbundling imports objects without changing a branch. The active prefix
component remains ad25e90; this directory only makes its history recoverable.
Consume its reviewed delta, not its entire older repository tree.

The adjacent integration-preview packet retains a passing consumer preflight
and a failed stale-map composition check. Neither establishes whole-repository
or native proof acceptance. A corrected canonical union is still required.
