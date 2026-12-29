# Historical manifest schemas and repository transport

The two original JSON bodies are retained byte-for-byte as `input_manifest.json.txt` and `manifest.json.txt`. They use historical stage-relative `relative_path` fields. They are not instances of the repository checker's current generic `files[].path` manifest format.

A separate schema-1 transport manifest binds each archival repository path to its complete byte length, SHA-256 and Git blob identity. The existing native materializer keeps the original stage-relative `.json` filename for the older controls manifest; only its repository archive location changes. The independent review locator record is archival evidence and is not added to the native stage merely to satisfy a repository check.

The review locator set has 147 payload identities, all represented exactly in the selected retained capsule. The older partial-context manifest records 125 original identities: 78 match current retained capsule files and 47 remain historical references outside this selected capsule. This correction does not claim that the entire old context was restored, completed, rebuilt or replayed.

The original payload-manifest body and frozen capsules must remain preserved when a current transport successor is introduced. Existing checkers, source/audit bytes, proof limits and acceptance requirements remain unchanged. A newly assembled successor must pass the ordinary maintenance gates; the failed original run remains failed and its native job remains skipped.
