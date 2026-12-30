#!/usr/bin/env bash
# Exercise acceptance and rejection without running Lean or using real proof objects.
set -euo pipefail
src=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
mkdir bin
cat > bin/lean <<'SH'
#!/usr/bin/env bash
set -eu
[[ "$1" == -j1 && "$2" == -o ]]
printf 'fake object\n' > "$3"
printf '%s\n' "$DIAGNOSTIC"
SH
cat > bin/checker <<'SH'
#!/usr/bin/env bash
set -eu
[[ "$1" == -v && "$2" == Fixture ]]
printf 'called\n' >> checked.log
SH
chmod +x bin/lean bin/checker
export PATH="$work/bin:$PATH" CHECKER="$work/bin/checker"
printf 'Fixture\n' > Test.modules
printf 'fixture\n' > Fixture.lean
reject() {
  local diagnostic=$1
  if DIAGNOSTIC="$diagnostic" bash "$src/stage68.sh" Test; then
    printf 'Unexpected success for %s\n' "$diagnostic" >&2
    exit 1
  fi
  [[ ! -e Fixture.checked && ! -e checked.log ]]
}
reject "depends on axioms: [sorryAx]"
reject "error: invalid type"
printf '%s\n' '#!/usr/bin/env bash' 'exit 2' > bin/grep
chmod +x bin/grep
reject "simulated grep error"
rm -- bin/grep
DIAGNOSTIC="clean fixture" bash "$src/stage68.sh" Test
sha256sum -c Fixture.checked
[[ "$(cat checked.log)" == called ]]
printf 'PASS: diagnostics and search errors rejected, clean case checked.\n'
