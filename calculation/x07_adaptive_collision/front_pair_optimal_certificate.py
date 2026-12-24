#!/usr/bin/env python3
"""Transcribe root's exact critical cycle into a standalone Lean certificate.

No ratio search is performed. Every retained edge is independently checked
against the shared proposed front map before literal Lean data are emitted.
"""
from pathlib import Path
import hashlib
import json

from front_pair_cycle_probe import front_pair_step

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT/'lean' if (ROOT/'lean').is_dir() else ROOT.parents[1]/'lean'
DATA = ROOT / 'front_pair_potential_search.json'


def nat_list(xs):
    return '[' + ','.join(str(x) for x in xs) + ']'


def tuple_list(xs):
    return '[' + ','.join('(' + ','.join(map(str, x)) + ')' for x in xs) + ']'


def main():
    report = json.loads(DATA.read_text())
    cycle = report['critical_cycle']
    states = [edge['source'] for edge in cycle]
    controls = [[edge['outer_control'], edge['front_control']] for edge in cycle]
    costs = [edge['erosion'] for edge in cycle]
    growths = [edge['growth'] for edge in cycle]
    n = len(cycle)
    assert n == 27 and sum(costs) == 17 and sum(growths) == 7
    for i, edge in enumerate(cycle):
        a, p, f = states[i]
        d, e = controls[i]
        assert 1 <= a <= 18 and 0 <= p <= 18 and 0 <= f <= 18
        assert d in (0, 1) and e in (0, 1)
        g = (a + d) // 10
        a1 = 2*a+d if g == 0 else a % 10+1
        c, (p1, f1) = front_pair_step(g, p, f, e)
        cost = 2*(1-g)*((p+c)//10)+g
        assert [a1, p1, f1] == edge['target'] == states[(i+1) % n]
        assert g == growths[i] and cost == costs[i]

    lines = [
        'import P196.X07AdaptiveZeros.FrontPairJoint',
        '',
        '/-! A matching27-edge cycle for the outer/two-cell frontier relaxation.',
        'It has erosion17 and7 overflows. All interfaces use the shared pure',
        'model. The deeper front bit and outer bit remain independent; no',
        'ordinary decimal realization or phase16 reachability is asserted. -/',
        'namespace X07AdaptiveZeros.FrontPairOptimal',
        '',
        'def states : List (Nat × Nat × Nat) := ' + tuple_list(states),
        'def controls : List (Nat × Nat) := ' + tuple_list(controls),
        'def erosions : List Nat := ' + nat_list(costs),
        'def growths : List Nat := ' + nat_list(growths),
        'def stateAt (i : Nat) : Nat × Nat × Nat := states.getD (i%27) (1,1,2)',
        'def controlAt (i : Nat) : Nat × Nat := controls.getD (i%27) (0,0)',
        'def erosionAt (i : Nat) : Nat := erosions.getD (i%27) 0',
        'def growthAt (i : Nat) : Nat := growths.getD (i%27) 0',
        '',
        'theorem critical_cycle_domains : ∀ i : Fin 27,',
        '    let s := stateAt i.val',
        '    let u := controlAt i.val',
        '    0<s.1 ∧ s.1≤18 ∧ s.2.1≤18 ∧ s.2.2≤18 ∧ u.1≤1 ∧ u.2≤1 := by decide',
        '',
        'theorem critical_cycle_edges : ∀ i : Fin 27,',
        '    let s := stateAt i.val',
        '    let u := controlAt i.val',
        '    let t := stateAt (i.val+1)',
        '    let g := frontPairOuterCarry s.1 u.1',
        '    g=growthAt i.val ∧ frontPairOuterNext s.1 u.1=t.1 ∧',
        '      frontPairStep g s.2.1 s.2.2 u.2=(t.2.1,t.2.2) ∧',
        '      frontPairErosion g s.2.1 s.2.2 u.2=erosionAt i.val := by decide',
        '',
        'theorem critical_cycle_totals :',
        '    states.length=27 ∧ controls.length=27 ∧ erosions.sum=17 ∧ growths.sum=7 := by decide',
        '',
        '/-- Every potential valid on all admitted two-cell edges must permit',
        'at least17/7 erasures per overflow. This is a relaxation statement. -/',
        'theorem width_potential_rate_lower_bound (weight allowance : Int)',
        '    (potential : Nat → Nat → Nat → Int)',
        '    (hbound : ∀ a p f d e : Nat, 0<a → a≤18 → p≤18 → f≤18 → d≤1 → e≤1 →',
        '      weight*(frontPairErosion (frontPairOuterCarry a d) p f e : Int)+',
        '        potential (frontPairOuterNext a d)',
        '          (frontPairStep (frontPairOuterCarry a d) p f e).1',
        '          (frontPairStep (frontPairOuterCarry a d) p f e).2 ≤',
        '        potential a p f+allowance*(frontPairOuterCarry a d : Int)) :',
        '    17*weight≤7*allowance := by',
    ]
    for i, edge in enumerate(cycle):
        a, p, f = edge['source']
        a1, p1, f1 = edge['target']
        d, e = controls[i]
        lines.append(f'  have h{i} := hbound {a} {p} {f} {d} {e}'
                     ' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)')
        lines.append(f'  change weight*{costs[i]}+potential {a1} {p1} {f1}≤'
                     f'potential {a} {p} {f}+allowance*{growths[i]} at h{i}')
    lines += [
        '  simp only [Int.mul_zero,Int.mul_one,Int.zero_add,Int.add_zero] at ' +
            ' '.join(f'h{i}' for i in range(n)),
        '  omega',
        '',
        'theorem no_stronger_front_pair_coefficient (weight allowance : Int)',
        '    (potential : Nat → Nat → Nat → Int) (hstrict : 7*allowance<17*weight) :',
        '    ¬(∀ a p f d e : Nat, 0<a → a≤18 → p≤18 → f≤18 → d≤1 → e≤1 →',
        '      weight*(frontPairErosion (frontPairOuterCarry a d) p f e : Int)+',
        '        potential (frontPairOuterNext a d)',
        '          (frontPairStep (frontPairOuterCarry a d) p f e).1',
        '          (frontPairStep (frontPairOuterCarry a d) p f e).2 ≤',
        '        potential a p f+allowance*(frontPairOuterCarry a d : Int)) := by',
        '  intro hbound',
        '  have hrate := width_potential_rate_lower_bound weight allowance potential hbound',
        '  omega',
        '',
        '#print axioms critical_cycle_domains',
        '#print axioms critical_cycle_edges',
        '#print axioms critical_cycle_totals',
        '#print axioms width_potential_rate_lower_bound',
        '#print axioms no_stronger_front_pair_coefficient',
        'end X07AdaptiveZeros.FrontPairOptimal',
        '',
    ]
    target = LEAN_ROOT / 'P196/X07AdaptiveZeros/FrontPairOptimal.lean'
    target.write_text('\n'.join(lines))
    output = {
        'status': 'All27 source-bound edges independently recomputed; Lean compile/replay pending',
        'input_path': str(DATA), 'input_sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(),
        'lean_path': str(target), 'lean_sha256': hashlib.sha256(target.read_bytes()).hexdigest(),
        'edges': n, 'erosion': sum(costs), 'overflows': sum(growths),
        'scope': 'Exact shared FrontPairJoint relaxation only; no ordinary realization or reachability asserted'
    }
    (ROOT / 'front_pair_optimal_certificate.json').write_text(json.dumps(output, indent=2)+'\n')
    print(json.dumps(output))


if __name__ == '__main__':
    main()
