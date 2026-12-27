set -euo pipefail
test "$GITHUB_REPOSITORY" = "taco-jpg/p196-algorithm"
test "$GITHUB_EVENT_NAME" = push
test "$GITHUB_REF_NAME" = "$EXPECTED_BRANCH"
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
/research/ci/d13_query22_reviewed_remaining45_publication_recovery_source02/**
/.github/workflows/research-d13-query22-reviewed-remaining45-publication-recovery-source02-ci.yml
/reports/research/d13-query22-reviewed-remaining45-publication-recovery-source02/**
P196_SPARSE
test -n "$GH_TOKEN"
P196_CHECKOUT_AUTH="$(printf 'x-access-token:%s' "$GH_TOKEN" | base64 -w0)"
printf '::add-mask::%s\n' "$P196_CHECKOUT_AUTH"
git config --local http.https://github.com/.extraheader "AUTHORIZATION: basic $P196_CHECKOUT_AUTH"
unset P196_CHECKOUT_AUTH
unset GH_TOKEN
export GIT_TERMINAL_PROMPT=0
export GIT_LFS_SKIP_SMUDGE=1
git -c protocol.version=2 fetch --no-tags --no-recurse-submodules --depth=1 --filter=blob:none origin "$GITHUB_SHA"
test "$(git rev-parse FETCH_HEAD)" = "$GITHUB_SHA"
git -c advice.detachedHead=false checkout --detach --force FETCH_HEAD
test "$(git rev-parse HEAD)" = "$GITHUB_SHA"
test "$(git rev-parse --is-shallow-repository)" = true
test "$(git rev-list --count HEAD)" = 1
test "$(git config --local remote.origin.partialclonefilter)" = blob:none
test "$(git config --local core.sparseCheckout)" = true
printf 'candidate_checkout_verified=%s\n' "$GITHUB_SHA"
