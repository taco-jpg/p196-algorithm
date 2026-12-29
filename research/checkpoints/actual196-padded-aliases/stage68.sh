#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=1
ck=${CHECKER:?}
for f in "$@";do
 while read -r m;do
   if test -s "$m.checked" && sha256sum -c "$m.checked" >/dev/null; then continue;fi
   echo "$m start" "$(date -u)" |tee -a stage68.log
   timeout 1200 lean -j1 -o "$m.olean" "$m.lean" 2>&1|tee "$m.log"
   if grep -E '(error:|sorryAx)' "$m.log"; then
     printf 'Refusing to mark %s checked after compiler diagnostics.\n' "$m" >&2
     exit 1
   else
     status=$?
     if [[ "$status" != 1 ]]; then
       printf 'Could not scan %s.log (grep exit %s).\n' "$m" "$status" >&2
       exit "$status"
     fi
   fi
   timeout 1200 "$ck" -v "$m" 2>&1|tee "$m.replay"
   sha256sum "$m.lean" "$m.olean" > "$m.checked"
   echo "$m passed" "$(date -u)"|tee -a stage68.log
 done < "$f.modules"
done
