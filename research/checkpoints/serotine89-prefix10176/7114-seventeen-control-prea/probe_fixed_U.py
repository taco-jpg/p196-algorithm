#!/usr/bin/env python3
"""One bounded incoming edge of fixed Z. Stop at first complete control.
Only the supplied width12 prefixes, at most4*19^3 candidates.
No absence theorem, generic inverse API, native Lean, or external access.
"""
from itertools import product
from pathlib import Path
import hashlib
import json
import runpy

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
INPUTS={
    '7114-seventeen-control-ancestry/probe_fixed_word.py':
      '835e5a12199d7f220a3e9803c71b57603b97311cbfe180f97af7f282ecd30f0c',
    '7114-seventeen-control/search_control.py':
      '42c6ced0f948e9ca0f08dbf6c812f8fb8075d6aaed0f119f1e64ab277e9d4a04',
    '7114-seventeen-control-prea/witness.json':
      '9685df5410d746e5ad46749426a430caef44efafc71c429b1903940f6e3f526d'}
Z=[3,4,4,14,11,7,14,7,11,14,4,4,3]

def main():
    for rel,h in INPUTS.items():
        assert hashlib.sha256((BASE/rel).read_bytes()).hexdigest()==h
    f=runpy.run_path(str(BASE/'7114-seventeen-control-ancestry/probe_fixed_word.py'))
    g=runpy.run_path(str(BASE/'7114-seventeen-control/search_control.py'))
    prior=json.loads((ROOT/'witness.json').read_text())
    result={'verification_status':'PYTHON_CHECKED_NOT_LEAN_ACCEPTED',
        'status':'SEARCHING','fixed_Z':Z,'U_width':12,'prefix_choices':[[12,a,b] for a,b in product([1,10],[3,12])],
        'declared_bound':4*19**3,'visited':0,'exact_word_matches':0,
        'zero11_realizer_failures':0,'input_sha256':INPUTS,
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'scope':'Only the preliminary supplied prefix domain; no exhaustive inverse claim.'}
    for a,b,x,y,z in product([1,10],[3,12],range(19),range(19),range(19)):
        half=[12,a,b,x,y,z];u=half+half[::-1]
        result['visited']+=1
        q,emitted,cs=f['step'](u)
        if cs[-1]!=1 or q!=Z: continue
        result['exact_word_matches']+=1
        ds=g['realize_digits'](u,True)
        if ds is None:
            result['zero11_realizer_failures']+=1
            continue
        n=f['value'](ds);rows=[]
        for t in range(13):
            digits=list(map(int,reversed(str(n))))
            pair=[v+w for v,w in zip(digits,digits[::-1])]
            next_pair,next_digits,carries=f['step'](pair)
            assert n%11==0 and n%3!=0
            if t==0: assert pair==u and carries[-1]==1 and len(digits)==12
            if t==1: assert pair==Z and len(digits)==13
            if t>=2:
                old=prior['rows'][t-1]
                assert str(n)==old['value'] and pair==old['pairword']
            rows.append({'time':t,'value':str(n),'width':len(digits),
                'digits_lsf':digits,'pairword':pair,'carries':carries,
                'mod11':n%11,'mod3':n%3,'palindrome':digits==digits[::-1]})
            if t<12:
                n=n+int(str(n)[::-1])
                assert n==f['value'](next_digits)
        assert [r['time'] for r in rows if r['palindrome']]==[12]
        clock=[r['carries'][-1] for r in rows[:-1]]
        assert clock==[1]+prior['clock']
        witness={'verification_status':'LITERAL_PYTHON_CHECKED_NOT_LEAN_ACCEPTED',
            'actual196_claim':False,'seed':rows[0]['value'],
            'first_palindrome_time':12,'final_palindrome':rows[-1]['value'],
            'all_rows_zero_mod11':True,'all_rows_nonzero_mod3':True,
            'clock':clock,'Z_time':1,'A_time':2,'B_time':3,'C_time':4,
            'same_fixed_Z_pairword':True,'same_A_B_C_integer_tail':True,
            'U_word':u,'rows':rows,'script_sha256':result['script_sha256'],
            'input_sha256':INPUTS,'U_carries':cs}
        (ROOT/'witness_first12.json').write_text(json.dumps(witness,indent=2)+'\n')
        result.update(status='FOUND_COMPLETE_FIRST12_CONTROL',seed=witness['seed'],
            U_word=u,U_carries=cs,emitted_Z_value=str(f['value'](emitted)),
            first_palindrome_time=12,stop_reason='First requested complete witness found.')
        break
    else:
        result['status']='NO_WITNESS_IN_SUPPLIED_FINITE_DOMAIN'
    (ROOT/'U_probe_result.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result,indent=2))

if __name__=='__main__': main()
