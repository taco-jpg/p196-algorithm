"""One bounded functional check of the new P196 tail adapter; no SAT calls."""
from pathlib import Path
from collections import defaultdict
import hashlib, importlib, json, sys

ROOT = Path('/workspace/scratch/41adaf5a294f')
D = ROOT/'inactive_tail_constructor'
OLD = ROOT/'first36_reachable_constructor/packet/source/dfa196_search'
SOURCE_SHA = 'd07ccce00a604868d498fed1dcb8329560d6a81189b1b4405cb7943a64ba6db9'


def sha(p):
    with p.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


class Pool:
    def __init__(self):
        self.top = 0
        self.obj2id = defaultdict(self.allocate)

    def allocate(self):
        self.top += 1
        return self.top

    def id(self, key):
        return self.obj2id[key]


class Fixture:
    """Original d/e/cutoff key convention, with no solver instance."""
    def __init__(self, n):
        self.k = n
        self.ids = Pool()
        for q in range(n):
            for a in range(19):
                for r in range(n):
                    self.ids.id(('d', q, a, r))
            for c in range(11):
                self.ids.id(('e', q, c))
        for q in range(20, n):
            self.ids.id(('P196AnchoredReachableCutoffV1', q))
        self.cnf = [[1, -2], [-3, 4]]
        self._anchored_successor_order_applied = True
        self._anchored_reachable_cutoff_applied = True

    def clause(self, clause):
        assert all(type(x) is int and 0 < abs(x) <= self.ids.top for x in clause)
        self.cnf.append(list(clause))


def assignment(f, cutoff):
    """A total deterministic DFA with an arbitrary active prefix and reset tail."""
    values = {}
    for key, var in f.ids.obj2id.items():
        tag, *fields = key
        if tag == 'd':
            q, a, r = fields
            target = (q+a+1) % cutoff if q < cutoff else 0
            values[var] = r == target
        elif tag == 'e':
            q, slot = fields
            values[var] = q < cutoff and (q+slot) % 3 == 0
        else:
            assert tag == 'P196AnchoredReachableCutoffV1'
            values[var] = fields[0] < cutoff
    return values


def satisfies(clauses, values):
    return all(any(values[abs(v)] == (v > 0) for v in clause) for clause in clauses)


def main():
    out = D/'controls/result.json'
    assert not out.exists(), 'Completed controls must not repeat'
    assert sha(D/'inactive_tail_adapter.py') == SOURCE_SHA
    assert sha(OLD/'reachable_cutoff_adapter.py') == '0e2f956ae6d87209153718dd79996bb477f2d2a771ed89a0c19199b8fee405b4'
    review = json.loads((D/'independent_source_review.json').read_bytes())
    assert review['status'] == 'PASS_SOURCE_CORRESPONDENCE_PENDING_NATIVE_WITNESS_GATE_AND_CONCRETE_CONSTRUCTOR'
    assert review['source']['sha256'] == SOURCE_SHA
    sys.dont_write_bytecode = True
    sys.path[:0] = [str(D), str(OLD)]
    adapter = importlib.import_module('inactive_tail_adapter')
    positives = negatives = duplicates = 0
    size_results = []
    for n in [20, 21, 23, 36]:
        f = Fixture(n)
        before_ids = dict(f.ids.obj2id)
        before_top = f.ids.top
        prefix = [c[:] for c in f.cnf]
        rec = adapter.add_inactive_tail_canonicalization(f, adapter.expected_parent_record(n))
        assert f.ids.top == before_top and dict(f.ids.obj2id) == before_ids
        assert f.cnf[:len(prefix)] == prefix
        clauses = f.cnf[len(prefix):]
        assert len(clauses) == 30*(n-20) and sum(map(len, clauses)) == 60*(n-20)
        assert rec['new_variables'] == rec['new_cutoff_variables'] == 0
        for cutoff in range(20, n+1):
            values = assignment(f, cutoff)
            assert satisfies(clauses, values)
            positives += 1
            if cutoff == n:
                continue
            # Keep total deterministic transitions while breaking exactly one reset row.
            for q, a in [(cutoff, 0), (n-1, 18)]:
                zero = f.ids.obj2id['d', q, a, 0]
                one = f.ids.obj2id['d', q, a, 1]
                assert values[zero] is True and values[one] is False
                values[zero], values[one] = False, True
                assert not satisfies(clauses, values)
                values[zero], values[one] = True, False
                negatives += 1
            for q, slot in [(cutoff, 0), (n-1, 10)]:
                v = f.ids.obj2id['e', q, slot]
                assert values[v] is False
                values[v] = True
                assert not satisfies(clauses, values)
                values[v] = False
                negatives += 1
        prior = [c[:] for c in f.cnf]
        try:
            adapter.add_inactive_tail_canonicalization(f, adapter.expected_parent_record(n))
        except ValueError:
            duplicates += 1
        else:
            raise AssertionError('Duplicate emission was accepted')
        assert f.cnf == prior and f.ids.top == before_top and dict(f.ids.obj2id) == before_ids
        size_results.append({'states':n, 'cutoffs':n-19, 'clauses':len(clauses), 'record':rec})
    assert (positives, negatives, duplicates) == (24, 80, 4)
    refusals = []
    def refusal(name, mutate, edit_record=None):
        f = Fixture(21)
        rec = adapter.expected_parent_record(21)
        mutate(f)
        if edit_record:
            edit_record(rec)
        old_ids, old_top, old_cnf = dict(f.ids.obj2id), f.ids.top, [c[:] for c in f.cnf]
        try:
            adapter.add_inactive_tail_canonicalization(f, rec)
        except ValueError:
            pass
        else:
            raise AssertionError('Expected preflight refusal: '+name)
        assert dict(f.ids.obj2id) == old_ids and f.ids.top == old_top and f.cnf == old_cnf
        refusals.append(name)
    refusal('missing_anchor_marker', lambda f:setattr(f, '_anchored_successor_order_applied', False))
    refusal('missing_cutoff_marker', lambda f:setattr(f, '_anchored_reachable_cutoff_applied', False))
    refusal('different_parent_record', lambda f:None, lambda r:r.update(clauses=r['clauses']+1))
    refusal('missing_cutoff_atom', lambda f:f.ids.obj2id.pop(('P196AnchoredReachableCutoffV1', 20)))
    refusal('missing_transition_atom', lambda f:f.ids.obj2id.pop(('d', 20, 18, 0)))
    refusal('missing_final_atom', lambda f:f.ids.obj2id.pop(('e', 20, 10)))
    refusal('aliased_atom_roles', lambda f:f.ids.obj2id.__setitem__(('e', 20, 10), f.ids.obj2id['d', 20, 18, 0]))
    refusal('state_count_below_anchors', lambda f:setattr(f, 'k', 19))
    refusal('boolean_state_count', lambda f:setattr(f, 'k', True))
    assert len(refusals) == 9
    result = {'schema':'p196-new-inactive-tail-adapter-controls-v1',
        'status':'PASS_NEW_ADAPTER_FUNCTIONAL_CONTROLS',
        'adapter_sha256':SOURCE_SHA, 'control_source_sha256':sha(Path(__file__)),
        'independent_source_review_sha256':sha(D/'independent_source_review.json'),
        'sizes':size_results, 'positive_total_DFA_assignments':positives,
        'negative_total_DFA_assignments':negatives, 'duplicate_emission_refusals':duplicates,
        'preflight_refusals_without_mutation':refusals, 'adapter_emissions':4,
        'old_adapter_emissions':0, 'solver_instances':0, 'solver_calls':0,
        'native_queries':0, 'Lean_calls':0, 'old_controls_repeated':0,
        'mathematical_acceptance_claimed':False, 'P196':'UNRESOLVED'}
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({'status':result['status'], 'result_sha256':sha(out),
        'positive_assignments':positives,'negative_assignments':negatives,
        'preflight_refusals':len(refusals),'duplicate_refusals':duplicates,'native_queries':0}))

if __name__ == '__main__':main()
