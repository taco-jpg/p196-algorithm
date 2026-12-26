#!/usr/bin/env python3
"""Emit a concrete Lean MEdge certificate only from a complete U5 exterior model."""
from pathlib import Path
import argparse
import json
import re
from u5_table import normalize, require

HERE = Path(__file__).resolve().parent


def ls(xs):
    return '[' + ', '.join(map(str, xs)) + ']'


def value(xs):
    answer = 0
    for coefficient in reversed(xs):
        answer = 10 * answer + coefficient
    return answer


def validate_exterior(model, target):
    require(model.get('status') == 'sat', 'A complete SAT exterior model is required.')
    rows = model['rows']
    T = target['period']
    require(len(rows) == T, 'Wrong temporal length.')
    K = len(rows[0])
    require(K > 0 and all(len(row) == K for row in rows), 'Exterior width must be fixed and positive.')
    for t, (B, frame) in enumerate(zip(rows, target['rows'])):
        require(all(type(x) is int and 0 <= x <= 18 for x in B) and B[0] > 0,
                f'Illegal exterior coefficient at phase {t}.')
        if frame['needs_exterior_guard']:
            require(max(B) >= 10, f'Missing nongrowth nonpalindrome guard at phase {t}.')
        dl, cl = normalize(B, 0)
        high_digits, ch = normalize(B[::-1], frame['high'])
        dr = high_digits[::-1]
        require(cl[-1] == frame['low'], f'Low physical cut mismatch at phase {t}.')
        require(ch[-1] == frame['gamma'], f'Wrong true overflow at phase {t}.')
        if frame['gamma']:
            require(dr[-1] == frame['lag'], f'Upper lag mismatch at phase {t}.')
            partner = [1] + dr[:-1]
        else:
            partner = dr
        require([a+b for a,b in zip(dl, partner)] == rows[(t+1)%T],
                f'Exterior temporal closure mismatch at phase {t}.')
    return rows, K


def state(B, frame):
    mid = 'none' if frame['midpoint'] is None else f"some {frame['midpoint']}"
    return f"⟨{ls(B)}, [({ls(frame['bulk'])}, {ls(frame['cap'])})], {mid}⟩"


def emit(model, target, namespace):
    require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*', namespace) is not None,
            'Use a simple Lean namespace identifier.')
    rows, width = validate_exterior(model, target)
    T = target['period']
    initial = target['rows'][0]
    half = rows[0] + initial['bulk'] * 2 + initial['cap']
    mid = [] if initial['midpoint'] is None else [initial['midpoint']]
    witness = value(half + mid + half[::-1])
    total_gain = sum(frame['counter_gain'] for frame in target['rows'])
    require(total_gain == 5, 'Unexpected complete-cycle gain.')
    lines = ['import P196.Bands.MultiCounterJunction.Cert', '',
        '/-! Concrete candidate: every complete-cycle claim requires kernel checking below. -/',
        f'namespace {namespace}', 'open Agent120.Neutral MultiCounterJunction',
        'set_option maxRecDepth 100000', 'set_option maxHeartbeats 24000000', '']
    for t, (B, frame) in enumerate(zip(rows, target['rows'])):
        lines.append(f'def state{t} : MState := {state(B, frame)}')
    lines += ['', 'def edges : List MEdge := [']
    for t, frame in enumerate(target['rows']):
        comma = ',' if t+1<T else ''
        add = 1 + frame['counter_gain']
        lines.append(f'  ⟨state{t}, state{(t+1)%T}, [⟨1, 0, 1⟩], [⟨1, 0, {add}⟩]⟩{comma}')
    lines += [']', '',
        'theorem cycle_ok : mcycleOK 10 1 edges state0 = true := by decide +kernel',
        'theorem minimum_counts : minCounts 1 edges = [2] := by decide +kernel',
        f'theorem cycle_gain : sumSub 1 edges = [{2*T}] ∧ sumAdd 1 edges = [{2*T+total_gain}] := by decide +kernel',
        'theorem family_lychrel (n : Nat) (hn : 2 ≤ n) :',
        '    Lychrel 10 (val 10 (evalTmpl state0 [n])) := by',
        '  apply lychrel_of_mcycle 10 1 edges state0 cycle_ok [n]',
        '  rw [minimum_counts]', '  exact ⟨hn, trivial⟩', '',
        f'def witness : Nat := {witness}',
        'theorem witness_value : val 10 (evalTmpl state0 [2]) = witness := by decide +kernel',
        'theorem witness_positive : 0 < witness := by decide +kernel',
        'theorem witness_lychrel : Lychrel 10 witness := by',
        '  rw [← witness_value]', '  exact family_lychrel 2 (Nat.le_refl _)',
        'theorem decimal_lychrel_exists : ∃ n, 0 < n ∧ Lychrel 10 n :=',
        '  ⟨witness, witness_positive, witness_lychrel⟩', '',
        '#print axioms cycle_ok', '#print axioms family_lychrel',
        '#print axioms witness_lychrel', '#print axioms decimal_lychrel_exists',
        f'end {namespace}', '']
    return '\n'.join(lines), dict(status='LEAN_SOURCE_GENERATED_NOT_YET_COMPILED',
        period=T, width=width, gain=total_gain, minimum_stock=2, witness=str(witness))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('model',type=Path)
    parser.add_argument('--target',type=Path,default=HERE/'target.json')
    parser.add_argument('--namespace',default='DecimalU5Certificate')
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    target=json.loads(args.target.read_text())
    model=json.loads(args.model.read_text())
    source,metadata=emit(model,target,args.namespace)
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(source)
    print(json.dumps(metadata,indent=2))


if __name__=='__main__':main()
