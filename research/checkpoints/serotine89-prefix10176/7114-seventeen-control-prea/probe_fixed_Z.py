#!/usr/bin/env python3
"""One supplied Z word only. Stop at a complete first11 control.
Reuses the frozen finite paired transition; no other family or U search.
"""
from pathlib import Path
import hashlib
import json
import runpy

ROOT = Path(__file__).resolve().parent
PRIOR = ROOT.parent/'7114-seventeen-control-ancestry'
HELPER_SHA256 = '835e5a12199d7f220a3e9803c71b57603b97311cbfe180f97af7f282ecd30f0c'
WITNESS_SHA256 = '9295c4c80b7a14c92f52cc3cc7fb352285e34f42c7cf1e2b3588fc42ba003af6'
Z = [3,4,4,14,11,7,14,7,11,14,4,4,3]
A = [6,8,9,9,3,16,8,16,3,9,9,8,6]

def main():
    helper=PRIOR/'probe_fixed_word.py'
    assert hashlib.sha256(helper.read_bytes()).hexdigest()==HELPER_SHA256
    prior_file=PRIOR/'witness.json'
    assert hashlib.sha256(prior_file.read_bytes()).hexdigest()==WITNESS_SHA256
    prior=json.loads(prior_file.read_text())
    f=runpy.run_path(str(helper))
    q,ds,cs=f['step'](Z)
    assert q==A and cs[-1]==0 and len(ds)==13
    n=f['realize'](Z)
    rows=[]
    for t in range(12):
        digits=list(map(int,reversed(str(n))))
        pair=[x+y for x,y in zip(digits,digits[::-1])]
        next_pair,next_digits,carries=f['step'](pair)
        assert n%11==0 and n%3!=0
        if t==0: assert pair==Z
        if t==1: assert pair==A
        if t>=2:
            old=prior['rows'][t-1]
            assert str(n)==old['value'] and pair==old['pairword']
        rows.append({'time':t,'value':str(n),'width':len(digits),
            'digits_lsf':digits,'pairword':pair,'carries':carries,
            'mod11':n%11,'mod3':n%3,'palindrome':digits==digits[::-1]})
        if t<11:
            n=n+int(str(n)[::-1])
            assert n==f['value'](next_digits)
    assert [r['time'] for r in rows if r['palindrome']]==[11]
    clock=[r['carries'][-1] for r in rows[:-1]]
    assert clock==[0]+prior['clock']
    witness={'verification_status':'LITERAL_PYTHON_CHECKED_NOT_LEAN_ACCEPTED',
        'actual196_claim':False,'seed':rows[0]['value'],
        'first_palindrome_time':11,'final_palindrome':rows[-1]['value'],
        'all_rows_zero_mod11':True,'all_rows_nonzero_mod3':True,
        'clock':clock,'same_fixed_A_pairword':True,
        'same_B_C_integer_tail':True,'A_time':1,'B_time':2,'C_time':3,
        'rows':rows,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'input_helper_sha256':HELPER_SHA256,'input_witness_sha256':WITNESS_SHA256,
        'finite_scope':{'Z_words_tested':1,'U_words_tested':0,
            'stop_reason':'Requested complete first12-or11 control found; no absence claim or further search.'}}
    (ROOT/'witness.json').write_text(json.dumps(witness,indent=2)+'\n')
    print(json.dumps({k:witness[k] for k in ['seed','first_palindrome_time','final_palindrome','clock','all_rows_zero_mod11','all_rows_nonzero_mod3','finite_scope']},indent=2))

if __name__=='__main__': main()
