
# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

import sys
sys.path.insert(0,str(_p196_migration_root / 'calculation/periodic/lattice-search/lattice-replay'))
_p196_migration_sys.path.insert(0, str(_p196_migration_root / 'calculation/periodic/lattice-search/finite-centre-search')); import kink_sat
_p196_migration_sys.path.insert(0, str(_p196_migration_root / 'calculation/periodic/lattice-search/finite-centre-search')); from kink_sat import *
def dump(fn, ri, out, base):
    kink_sat.b = base
    L = kink_sat.lattice_data(parse(fn)[ri])
    with open(out, 'w') as f:
        f.write(f"{L['p']} {L['nB']} {L['m']} {base}\n" + ' '.join(map(str, L['gam'])) + '\n')
        for t in range(L['p']): f.write(' '.join(map(str, L['Wt'][t])) + '\n')
        for t in range(L['p']): f.write(' '.join(map(str, L['cup'][t])) + '\n')
    return L
if __name__ == '__main__':
    fn, ri, out, base = sys.argv[1], int(sys.argv[2]), sys.argv[3], int(sys.argv[4])
    L = dump(fn, ri, out, base)
    print('p', L['p'], '|B|', L['nB'], 'm', L['m'], 'gam', ''.join(map(str, L['gam'])), 'S', sum(L['gam']))
