set -euo pipefail
test "$GITHUB_REPOSITORY" = "taco-jpg/p196-algorithm"
test "$GITHUB_EVENT_NAME" = push
test "$GITHUB_REF_NAME" = "$EXPECTED_BRANCH"
test "$EXPECTED_BRANCH" = "research/d13-query22-original36-required9-late-seven-source02-ci"
test "$GITHUB_RUN_ATTEMPT" = 1
[[ "$GITHUB_SHA" =~ ^[0-9a-f]{40}$ ]]
cd "$GITHUB_WORKSPACE"
test ! -e .git
git --version
git init .
git remote add origin https://github.com/taco-jpg/p196-algorithm
git config --local gc.auto 0
git config --local remote.origin.fetch "+refs/heads/$EXPECTED_BRANCH:refs/remotes/origin/$EXPECTED_BRANCH"
git config --local remote.origin.tagOpt --no-tags
git config --local remote.origin.promisor true
git config --local remote.origin.partialclonefilter blob:none
git config --local core.sparseCheckout true
git config --local core.sparseCheckoutCone false
mkdir -p .git/info
cat > .git/info/sparse-checkout <<'P196_SPARSE'
/research/ci/d13_query22_original36_required9_late_seven_source02/**
/.github/workflows/research-d13-query22-original36-required9-late-seven-source02-ci.yml
/lean/lean-toolchain
/.gitattributes
/.gitignore
/AGENTS.md
/reports/research/d13-query22-original36-required9-late-seven-source02/**
P196_SPARSE
test -n "$GH_TOKEN"
P196_CHECKOUT_AUTH="$(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)"
printf '::add-mask::%s\n' "$P196_CHECKOUT_AUTH"
git config --local http.https://github.com/.extraheader "AUTHORIZATION: basic $P196_CHECKOUT_AUTH"
unset P196_CHECKOUT_AUTH
unset GH_TOKEN
export GIT_TERMINAL_PROMPT=0
export GIT_LFS_SKIP_SMUDGE=1
git -c protocol.version=2 fetch --no-tags --no-recurse-submodules --depth=50 --filter=blob:none origin "$GITHUB_SHA"
test "$(git rev-parse FETCH_HEAD)" = "$GITHUB_SHA"
git -c advice.detachedHead=false checkout --detach --force FETCH_HEAD
test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
test "$(git rev-parse --is-shallow-repository)" = true
test "$(git rev-list --count HEAD)" = 50
test "$(git config --local remote.origin.partialclonefilter)" = blob:none
test "$(git config --local core.sparseCheckout)" = true
mapfile -t P196_ACTUAL_CHAIN < <(git rev-list --first-parent HEAD)
test "${#P196_ACTUAL_CHAIN[@]}" = 50
test "${P196_ACTUAL_CHAIN[0]}" = "$GITHUB_SHA"
test "${P196_ACTUAL_CHAIN[1]}" = "d9bde28bf13fee31a46474a56b7653a238136cf5"
test "${P196_ACTUAL_CHAIN[2]}" = "297bbaf91ebad71732656b584f4e460a123e91d3"
test "${P196_ACTUAL_CHAIN[3]}" = "43492edbd8c0c6fa98d1ec2c2b4b503e77deb6e3"
test "${P196_ACTUAL_CHAIN[4]}" = "4901894fcf05d25a63251d00b1935ae448ae1baa"
test "${P196_ACTUAL_CHAIN[5]}" = "14a516f67ebb230b141ee860d6de66ddd161ad39"
test "${P196_ACTUAL_CHAIN[6]}" = "7718b369119f0ac9e57aedfde26d57f5f484bdcd"
test "${P196_ACTUAL_CHAIN[7]}" = "20642b0dde3b3d90b5704ec5759492fd39f39977"
test "${P196_ACTUAL_CHAIN[8]}" = "babb5cc579fb31ab725b99cf1ad9f8cc373b1156"
test "${P196_ACTUAL_CHAIN[9]}" = "f132abd94351b8f741d33e2da6a12af803a7784f"
test "${P196_ACTUAL_CHAIN[10]}" = "68dc03de8f4bb6af7abe094e9b973f7485c57d2b"
test "${P196_ACTUAL_CHAIN[11]}" = "1919aa27a4504083dd1a00e04d9fa245ac6e401f"
test "${P196_ACTUAL_CHAIN[12]}" = "8b63da15c6f48cef2feba580774060e369f8eea0"
test "${P196_ACTUAL_CHAIN[13]}" = "21323f74870bf5fb0825c0bf0b64b96b46403a18"
test "${P196_ACTUAL_CHAIN[14]}" = "8a7283d771c2680af95e16782e65c76ff7fc72a5"
test "${P196_ACTUAL_CHAIN[15]}" = "3df36e854f615e869a423bbf52ebbc0a069219ef"
test "${P196_ACTUAL_CHAIN[16]}" = "cc37ac37a5d5bb5018bb927fdedf3a1ef7c0818a"
test "${P196_ACTUAL_CHAIN[17]}" = "c9f29cb5e061f84201d89a621644dcbb6a6c460c"
test "${P196_ACTUAL_CHAIN[18]}" = "ef65046bb5b663c1c8c82abd6918db3012666e9b"
test "${P196_ACTUAL_CHAIN[19]}" = "dfdb414ceea7eceec75374e02f24087c41ade4f9"
test "${P196_ACTUAL_CHAIN[20]}" = "2a1f014ff337a765d28124ad1406a6b51820dff6"
test "${P196_ACTUAL_CHAIN[21]}" = "d78a910ba1dba5da5115fc86a2d0a8c65876f0bf"
test "${P196_ACTUAL_CHAIN[22]}" = "31751a235b47135d65784a0bb0782b76c614e891"
test "${P196_ACTUAL_CHAIN[23]}" = "d3fff25a4aa32d6161d8a324ed1ecd081db0f1b3"
test "${P196_ACTUAL_CHAIN[24]}" = "8dfffac9f0f60cdef6f416d64814875610360cef"
test "${P196_ACTUAL_CHAIN[25]}" = "0993a1e02f9960048c20e37699cf6587d652e950"
test "${P196_ACTUAL_CHAIN[26]}" = "a4518ded5a2cda1b0f6cfcfc1c9e85470fcb45bb"
test "${P196_ACTUAL_CHAIN[27]}" = "8288cf6b7a356291402909a14fa6aed8067c0197"
test "${P196_ACTUAL_CHAIN[28]}" = "c58404bf184b70e9a60b753b48350db86cd44e2c"
test "${P196_ACTUAL_CHAIN[29]}" = "977bc65d8663663dac1aebfd61f78f00db9cc7ad"
test "${P196_ACTUAL_CHAIN[30]}" = "1c91e0b117a0de341b374f9aa0417e86c17cf078"
test "${P196_ACTUAL_CHAIN[31]}" = "85832fc019c9d6e288ffc728193531850ebf9b08"
test "${P196_ACTUAL_CHAIN[32]}" = "3893cd861010acd2e187a22a22191765cbc11838"
test "${P196_ACTUAL_CHAIN[33]}" = "b72fe5248837ad86d3cd8a374782df88002c8f28"
test "${P196_ACTUAL_CHAIN[34]}" = "db32399241f30863f4251bf4e7fb751ca0b5d1fe"
test "${P196_ACTUAL_CHAIN[35]}" = "bde263789f791b7a25b01c9833dfb771f940762d"
test "${P196_ACTUAL_CHAIN[36]}" = "4edb72706007bf65ecd77599c1cec02dcf9e4ebf"
test "${P196_ACTUAL_CHAIN[37]}" = "50ede7f45a3ae0edab8c9006a1322352789bca09"
test "${P196_ACTUAL_CHAIN[38]}" = "427df77d30acc6d1019e5ef7f2021aa6ab555141"
test "${P196_ACTUAL_CHAIN[39]}" = "eb3aac8fcee8d654ec20d46f782fab50a5b33641"
test "${P196_ACTUAL_CHAIN[40]}" = "73822fa2942bcd7d4a7f8b444773c59134e7948d"
test "${P196_ACTUAL_CHAIN[41]}" = "383eeff75cd319f9f28b3e2b4a65eb9d96f868f9"
test "${P196_ACTUAL_CHAIN[42]}" = "0ccf00156e09fcd456f0dd6cb9e478a80862ca34"
test "${P196_ACTUAL_CHAIN[43]}" = "a6311dd9e31574dc59315da34f693468ed345f5b"
test "${P196_ACTUAL_CHAIN[44]}" = "8e2eeff8690cc65a48a3d085d4c73b55453f1f14"
test "${P196_ACTUAL_CHAIN[45]}" = "a795e127eb18c7b57f97dcebfd93e57cbab99e0a"
test "${P196_ACTUAL_CHAIN[46]}" = "86235570ec720b3ec45ee2f8da1c17f16381b0ec"
test "${P196_ACTUAL_CHAIN[47]}" = "82b18e6a414bd0c2aad907c3808fb92e2a27c1bc"
test "${P196_ACTUAL_CHAIN[48]}" = "cb91c88960ffef1f7037a95b4ff1b35dece23918"
test "${P196_ACTUAL_CHAIN[49]}" = "0abceb96d4ac29d3842c4c8785b2479125a49a08"
git merge-base --is-ancestor 0abceb96d4ac29d3842c4c8785b2479125a49a08 "$GITHUB_SHA"
P196_CHECKOUT_PATHS="research/ci/d13_query22_original36_required9_late_seven_source02/CHECKOUT_PATHS.txt"
export P196_CHECKOUT_PATHS
python3 - <<'PY'
import hashlib, os, re
from pathlib import Path
p = Path(os.environ["P196_CHECKOUT_PATHS"])
assert p.is_file() and not p.is_symlink()
raw = p.read_bytes()
assert 0 < len(raw) <= 2 * 1024**2
assert hashlib.sha256(raw).hexdigest() == os.environ["CHECKOUT_PATHS_SHA256"]
lines = raw.decode("utf-8").splitlines()
assert lines == sorted(set(lines))
report = "/reports/research/d13-query22-original36-required9-late-seven-source02/**"
for line in lines:
    assert line.startswith("/") and not line.startswith("//")
    assert ".." not in line.split("/") and "\\" not in line
    assert line == report or re.fullmatch(r"/[A-Za-z0-9_./-]+", line)
required = {"/research/ci/d13_query22_original36_required9_late_seven_source02/source_pins_chain.json", "/research/ci/d13_query22_original36_required9_late_seven_source02/CALLER_ENVELOPE.json", "/research/ci/d13_query22_original36_required9_late_seven_source02/CHECKOUT_PATHS.txt", "/research/ci/d13_query22_original36_required9_late_seven_source02/CHECKOUT_CANDIDATE.sh", "/.github/workflows/research-d13-query22-original36-required9-late-seven-source02-ci.yml", "/lean/lean-toolchain", "/.gitattributes", "/.gitignore", "/AGENTS.md", report}
assert required <= set(lines)
PY
git sparse-checkout set --no-cone --stdin < "$P196_CHECKOUT_PATHS"
test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
test "$(git rev-parse --is-shallow-repository)" = true
test "$(git rev-list --count HEAD)" = 50
git diff --exit-code HEAD --
printf 'candidate_checkout_verified=%s\n' "$GITHUB_SHA"
