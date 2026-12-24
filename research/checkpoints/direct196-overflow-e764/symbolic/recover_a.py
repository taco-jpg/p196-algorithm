"""Restore the A artifacts lost with the executor, checking saved DFA digests.

This is interruption recovery, not a new mathematical search or verification.
The exact first-two-inverse symbolic seed is unchanged. Numerical tables remain
computational; generic Lean contracts do not certify the emitted instances.
"""
from pathlib import Path
import json
import hashlib
import zipfile
from longcompatible_nfa import NFA, ALPHABET, prefix_star_suffix, run_layers

HERE=Path(__file__).parent

def union_nfa(parts):
    states=[('union_root',)]
    table=[[set() for _ in range(ALPHABET)]]
    finals=set()
    for branch,nfa in enumerate(parts):
        offset=len(states)
        states.extend((branch,s) for s in nfa.states)
        table.extend([{r+offset for r in dests} for dests in row] for row in nfa.table)
        finals.update(q+offset for q in nfa.finals)
        if nfa.initial in nfa.finals:finals.add(0)
        for a in range(ALPHABET):
            table[0][a].update(q+offset for q in nfa.table[nfa.initial][a])
    return NFA(0,finals,states,table)

def main():
    dest=HERE/'a'
    if (dest/'STATUS.json').exists():
        raise SystemExit('Saved A layers already exist; do not repeat recovery.')
    zero_suffixes=[[5,5],[5,14],[14,5],[14,14],[5,9]]
    parts=[prefix_star_suffix([2,15,2],0,[[2,15],[2,17]]),
           prefix_star_suffix([14,5,0],0,zero_suffixes),
           prefix_star_suffix([14,14,0],0,zero_suffixes),
           prefix_star_suffix([14,14,9],9,[[14,5],[14,14]])]
    seed=union_nfa(parts)
    result=run_layers(seed,dest,label='A arbitrary-gap symbolic third through eighth inverse',
        first_inverse_depth=2,layers=6,provenance=dict(
            tool_sha256=hashlib.sha256((HERE/'longcompatible_nfa.py').read_bytes()).hexdigest(),
            source='P196.Direct196Overflow.ZeroGapASecond.predecessors',
            source_status='complete Lean draft pending compilation',
            seed='union of all eleven follower0 and three follower11 parameterized families',
            parameter='all m>=0; first two inverse identities reused, not recomputed',
            scope='LongCompatible prefixes only; no ordinary short-crossing theorem'))
    expected=json.loads((HERE/'a_expected_dfa_hashes.json').read_text())
    actual=[[str(x['inverse_depth']),x['canonical_dfa_sha256']] for x in result['layers']]
    assert actual==expected,(actual,expected)
    receipt=dict(status='RECOVERED_CANONICAL_DFA_HASHES_MATCH',checked_layers=actual,
        limit='Only canonical DFA hashes were retained before the outage; old intermediate-byte hashes were unavailable.',
        mathematical_status='COMPUTATIONAL_ONLY')
    (dest/'RECOVERY.json').write_text(json.dumps(receipt,indent=2)+'\n')
    with zipfile.ZipFile(HERE/'a_recovered.zip','w',zipfile.ZIP_DEFLATED) as archive:
        for p in sorted(dest.iterdir()):archive.write(p,'a/'+p.name)
        for name in ['recover_a.py','a_expected_dfa_hashes.json','longcompatible_nfa.py']:
            archive.write(HERE/name,name)
    print(json.dumps(receipt))

if __name__=='__main__':main()
