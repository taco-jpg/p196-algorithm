set -euo pipefail
mkdir -p more
for mod in 2 3 4 5 6 7 8 10;do for edge in 2 4 6 7 8 10 12;do echo "2 $edge $mod 6"; done; done | xargs -P 6 -n 4 bash -c './search "$@" 210 54 75000 400 >more/$1-$2-$3-$4.log' _
