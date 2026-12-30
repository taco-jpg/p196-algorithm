"""Project only the pinned compact slice's stored chains to existing Lean words.

This performs no trajectory search, SAT calls, or transducer reconstruction.
The 31 original certificate references reuse their existing kernel proofs.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'defect_research/twenty_one_state_slice/certificate.json'
PIN = '171f1b318f51d2040f92f56d85f51c9a87949aeafdc96abd5a7c7f6f03061d12'
OUT = ROOT / 'research/lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound'
NS = 'Agent104.DFASafety.TwentyOneStateLowerBound'


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def folded(value):
    digits = [int(x) for x in str(value)]
    require(digits[0] > 0, 'Noncanonical stored integer')
    n = len(digits)
    return [[digits[i] + digits[-1-i] for i in range(n // 2)],
            None if n % 2 == 0 else digits[n // 2]]


def word(value):
    pairs, center = value
    return '⟨[' + ', '.join(map(str, pairs)) + '], ' + (
        'none' if center is None else 'some ' + str(2 * center)) + '⟩'


def list_expr(values):
    return '[' + ', '.join(values) + ']'


def header(imports, namespace):
    return '\n'.join('import ' + name for name in imports) + '\n\n' + (
        '/-! Exact saved finite evidence for the compact twenty-state contradiction.\n'
        'The final palindrome is omitted: its predecessor supplies the forbidden word. -/\n'
        f'namespace {namespace}\n'
        'open Agent107.FoldedTransducer Agent107.FoldedDFA\n'
        'open FinitePrefixCertificate\n'
        'set_option Elab.async false\n'
        'set_option maxRecDepth 100000\n'
        'set_option maxHeartbeats 8000000\n\n')


def save(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    raw = text.encode()
    require(not path.exists() or path.read_bytes() == raw,
            'Refusing to overwrite a different proof source: ' + str(path))
    path.write_bytes(raw)
    return dict(path=str(path.relative_to(ROOT)), sha256=sha(raw), bytes=len(raw))


def main():
    raw = SOURCE.read_bytes()
    require(sha(raw) == PIN, 'Compact certificate pin differs')
    cert = json.loads(raw)
    rows = cert['negative_witnesses']
    require(len(rows) == 74 and [r['index'] for r in rows] == list(range(74)),
            'Negative selector ordering differs')
    for r in rows:
        require(len(r['integers']) >= 2 and folded(r['integers'][0]) == r['fold'],
                'Stored initial projection differs')
    fresh = [r for r in rows if r['reuse_twenty_negative_index'] is None]
    require(len(fresh) == 43, 'Fresh/reused partition differs')
    sources = []
    route = {}
    endpoints = {}
    for offset in range(0, len(fresh), 16):
        part = f'Part{offset // 16 + 1:02d}'
        namespace = NS + '.NegativeParts.' + part
        module = 'P196.FoldedDFAMonitor.TwentyOneStateLowerBound.NegativeParts.' + part
        block = fresh[offset:offset + 16]
        s = header(['P196.FoldedDFAMonitor.FinitePrefixCertificate.Certificate'], namespace)
        names = []
        for r in block:
            name = f"row{r['index']:02d}"
            names.append(name)
            route[r['index']] = ('NegativeParts.' + part, name)
            words = [folded(n) for n in r['integers'][:-1]]
            s += (f"/-- Compact saved negative index {r['index']}. -/\n"
                  f'def {name} : NegativeWitness := '
                  f'⟨{word(words[0])}, {list_expr([word(w) for w in words[1:]])}⟩\n\n'
                  f'theorem {name}_checked :\n'
                  f'    checkBadChain {name}.initial {name}.tail = true := by\n'
                  '  decide +kernel\n\n')
        s += f'def rows : List NegativeWitness := {list_expr(names)}\n\n'
        s += ('theorem rows_checked :\n'
              '    ∀ r ∈ rows, checkBadChain r.initial r.tail = true := by\n'
              '  intro r hr\n'
              f'  change r ∈ {list_expr(names)} at hr\n')
        for name in names:
            s += ('  rcases List.mem_cons.mp hr with h | hr\n'
                  '  · subst r\n'
                  f'    exact {name}_checked\n')
        s += f'  cases hr\n\n#print axioms rows_checked\nend {namespace}\n'
        sources.append(save(OUT / 'NegativeParts' / (part + '.lean'), s))
        endpoints[module] = [namespace + '.rows_checked']

    module = 'P196.FoldedDFAMonitor.TwentyOneStateLowerBound.Negatives'
    s = header(list(endpoints) + ['P196.FoldedDFAMonitor.TwentyStateLowerBound.Checks'], NS)
    literals = [word(r['fold']) for r in rows]
    s += f'def negativeWords : List Word := {list_expr(literals)}\n\n'
    s += ('def negativeWord (i : Fin 74) : Word :=\n'
          '  negativeWords.getD i.val ⟨[], none⟩\n\n'
          'theorem negativeWord_mem_checked :\n'
          '    ∀ i : Fin 74, negativeWord i ∈ negativeWords := by\n'
          '  decide +kernel\n\n'
          'private theorem all_negativeWords_rejected {N : Nat} (M : DFA N)\n'
          '    (hc : Closed M) (hs : Safe M) :\n'
          '    ∀ w ∈ negativeWords, ¬ M.accepts w := by\n'
          '  intro w hw\n'
          f'  change w ∈ {list_expr(literals)} at hw\n')
    for r in rows:
        s += ('  rcases List.mem_cons.mp hw with h | hw\n'
              '  · subst w\n')
        old = r['reuse_twenty_negative_index']
        if old is not None:
            s += ('    exact badChain_rejected M hc hs _ _\n'
                  f'      (TwentyStateLowerBound.negative_transitions_checked ⟨{old}, by decide⟩)\n')
        else:
            prefix, name = route[r['index']]
            s += (f'    exact badChain_rejected M hc hs {prefix}.{name}.initial '
                  f'{prefix}.{name}.tail\n'
                  f'      ({prefix}.rows_checked _ (by decide +kernel))\n')
    s += ('  cases hw\n\n'
          'theorem negativeWord_rejected {N : Nat} (M : DFA N)\n'
          '    (hc : Closed M) (hs : Safe M) (i : Fin 74) :\n'
          '    ¬ M.accepts (negativeWord i) :=\n'
          '  all_negativeWords_rejected M hc hs _ (negativeWord_mem_checked i)\n\n'
          'theorem final_negative_rejected {N : Nat} (M : DFA N)\n'
          '    (hc : Closed M) (hs : Safe M) :\n'
          '    ¬ M.accepts ⟨[13, 11], none⟩ := by\n'
          '  exact negativeWord_rejected M hc hs ⟨73, by decide⟩\n\n'
          '#print axioms negativeWord_mem_checked\n'
          '#print axioms negativeWord_rejected\n'
          '#print axioms final_negative_rejected\n'
          f'end {NS}\n')
    sources.append(save(OUT / 'Negatives.lean', s))
    endpoints[module] = [NS + '.' + name for name in
                         ['negativeWord_mem_checked', 'negativeWord_rejected', 'final_negative_rejected']]
    manifest = dict(schema='p196-compact21-negative-sources-v1', status='UNCOMPILED',
        certificate_sha256=PIN, generator_sha256=sha(Path(__file__).read_bytes()),
        sources=sources, endpoint_modules=endpoints, negative_words=74,
        original20_proofs_reused=31, fresh_saved_chains=43,
        fresh_folded_transitions=sum(len(r['integers'])-2 for r in fresh),
        final_palindromes_omitted=True, ordinary_center_doubled_once=True,
        trajectories=0, solver_calls=0, full_NativeContinuation_plan_preserved=True)
    (SOURCE.parent / 'negative_sources_manifest.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print(json.dumps(manifest, indent=2))


if __name__ == '__main__':
    main()
