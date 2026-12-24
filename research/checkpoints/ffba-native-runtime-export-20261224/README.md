# Pinned native runtime recovery

This branch exports tools only. It installs Lean `leanprover/lean4:v4.19.0` and builds the official `leanprover/lean4checker` tool at `e11f65c651edd58d68ba260015d2bfde5102cd7f`, using the successful provisioning recipe from commit `191f72494e6354c89084326fd048f6b32820ef04`.

The exporter requires Lean SHA256 `92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023` and checker SHA256 `4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9`. It packages the complete installed toolchain and official checker checkout/build support, excluding only Git metadata. Dynamic host libraries are preserved separately as evidence; they are not substituted into the receiving host.

Every regular file is hashed before capture and checked in the completed archive. Runtime symlinks must resolve inside their original package root and are rewritten to relative links. The manifest binds each file, directory and symlink. Any missing or changed file, unexpected P196 path, unresolved library, tool mismatch or incomplete archive makes export fail.

No P196 source is compiled and no P196 object is replayed. Existing mathematical acceptance records, unknown session75487, main and the research archive ref remain unchanged. A runtime export PASS gives zero mathematical credit.

Repository-maintenance checks run before tool provisioning. Their generated catalogs and logs are evidence only. Native materialization must verify the outer artifact, bundle, complete manifest and exact tool identities before using this runtime for separately authorized new work.
