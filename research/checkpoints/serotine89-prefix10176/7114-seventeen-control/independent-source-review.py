#!/usr/bin/env python3
"""Read-only source/data review; never invokes Lean or any search."""
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT=Path(__file__).resolve().parent
BASE=ROOT.parent
SOURCE=ROOT/'SeventeenBranchControl.lean.txt'
AUDIT=ROOT/'SeventeenBranchControl.expected-audit.lean.txt'
FOUNDATION=Path('/workspace/scratch/76779bbf1a69/prior11-research/runs/51675628732/intake/original/proof/work/P196/Foundations/LychrelDigitSums.lean')
PINS={SOURCE:'c0b45dee402f574ecb7f6c62d2dd3a8ce1305a92a15773a4a8feddd3f4add90a',
      AUDIT:'d49d8e8ee65384df81a344e1d21ba0d93362aff41e617cbae185edad50dd982b',
      FOUNDATION:'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'}
CHECKS=[]
def check(name, ok, detail=None):
    CHECKS.append({'name':name,'pass':bool(ok),'detail':detail})
    assert ok, name
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def norm(s): return re.sub(r'\s+',' ',s).strip()

def main():
    for p,h in PINS.items(): check('pin:'+p.name,sha(p)==h)
    s=SOURCE.read_text(); a=AUDIT.read_text()
    first_path=ROOT/'witness.json'
    earlier_path=BASE/'7114-seventeen-control-ancestry/witness.json'
    first=json.loads(first_path.read_text()); earlier=json.loads(earlier_path.read_text())
    check('first10_witness_pin',sha(earlier_path)=='9295c4c80b7a14c92f52cc3cc7fb352285e34f42c7cf1e2b3588fc42ba003af6')
    public=['complete_seventeen_branch_control','complete_two_ancestor_seventeen_control']
    check('exact_two_public_theorems',re.findall(r'^theorem (\w+)',s,re.M)==public)
    check('sole_foundation_import',re.findall(r'^import (\S+)',s,re.M)==['P196.Foundations.LychrelDigitSums'])
    check('sole_target_audit_import',re.findall(r'^import (\S+)',a,re.M)==['P196.Prefix10176.SeventeenBranchControl'])
    clean=re.sub(r'/\-.*?\-/','',s,flags=re.S)
    clean=re.sub(r'--[^\n]*','',clean)
    check('no_banned_constructs',not re.search(r'\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac|implemented_by|extern)\b',clean))
    check('strict_source_options','set_option autoImplicit false' in s and 'set_option Elab.async false' in s)
    examples=re.findall(r'\nexample\s*:\s*(.*?)\s*:= by\s+exact ([\w.]+)',a,re.S)
    check('exact_two_closed_fulltype_examples',len(examples)==2)
    check('both_axiom_queries',re.findall(r'^#print axioms (\S+)',a,re.M)==['P196.Prefix10176.SeventeenBranchControl.'+n for n in public])
    f=FOUNDATION.read_text()
    check('original_canonical_contract',norm('def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n') in norm(f))
    check('original_step_contract','def step (n : Nat) : Nat := n + reverse10 n' in f)
    check('actual_carry_recurrence','| i + 1 => (q i + carry q i) / 10' in f)

    def table(name):
        start=re.search(r'^def '+name+r'\b',s,re.M).start()
        body=s[start:].split('\n\n',1)[0]
        return dict(re.findall(r'^\s*\| (\d+|_) => (.+)$',body,re.M))
    def val(name,t):
        tab=table(name); e=tab.get(str(t),tab['_'])
        if '(commonIndex t)' in e:
            base=e.split()[0]
            return val(base,max(0,t-2))
        return ast.literal_eval(e)
    check('common_index_exact', '⟨t.val - 2, by have ht := t.isLt; omega⟩' in s)
    check('first_digit_function','(digitList t).getD i 0' in s)
    check('earlier_digit_function','(earlierDigitList t).getD i 0' in s)
    bindings=[('rowValue','value'),('rowWidth','width'),('digitList','digits_lsf'),('pairList','pairword'),('carryList','carries')]
    earlier_names=['earlierValue','earlierWidth','earlierDigitList','earlierPairList','earlierCarryList']
    for tag,w,names in [('first',first,[x[0] for x in bindings]),('earlier',earlier,earlier_names)]:
        for row in w['rows']:
            t=row['time']
            for name,(_,key) in zip(names,bindings):
                expected=int(row[key]) if key=='value' else row[key]
                check(f'{tag}_row{t}_{key}',val(name,t)==expected)
        check(tag+'_stored_first_hit',w['first_palindrome_time']==(8 if tag=='first' else 10))
        check(tag+'_stored_residues',all(r['mod11']==0 and r['mod3']!=0 for r in w['rows']))

    endpoints=[]
    for i,(name,w) in enumerate(zip(public,[first,earlier])):
        h=re.search(r'^theorem '+name+r'\s*:\s*(.*?)\s*:= by',s,re.M|re.S).group(1)
        check(name+'_fulltype_equal',norm(h)==norm(examples[i][0]))
        check(name+'_audit_application',examples[i][1]=='P196.Prefix10176.SeventeenBranchControl.'+name)
        rows=w['rows']; seed=w['seed']; final=w['first_palindrome_time']
        edges=[tuple(map(int,x)) for x in re.findall(r'\bstep (\d+) = (\d+)',h)]
        check(name+'_all_literal_edges',edges==[(int(x['value']),int(y['value'])) for x,y in zip(rows,rows[1:])])
        check(name+'_exact_first_hit',f'Palindrome (orbit {seed} {final})' in h and f'∀ t : Nat, t < {final} → ¬ Palindrome (orbit {seed} t)' in h)
        check(name+'_all_row_domain',h.count('∀ t : Fin '+str(final+1)+',')==5)
        prefix=re.findall(r'columnSum \((digits|earlierDigits) ⟨(\d+), by decide⟩\) (\d+) (\d+) = (\d+)',h)
        cuts=re.findall(r'carry \(columnSum \((digits|earlierDigits) ⟨(\d+), by decide⟩\) (\d+)\) (\d+) = (\d+)',h)
        for k,(fun,t,width,index,value) in enumerate(prefix):
            r=rows[int(t)]
            check(f'{name}_prefix{k}',int(width)==r['width'] and r['pairword'][int(index)]==int(value))
        for k,(fun,t,width,index,value) in enumerate(cuts):
            r=rows[int(t)]
            check(f'{name}_carry{k}',int(width)==r['width'] and r['carries'][int(index)]==int(value))
        clock=[int(value) for fun,t,width,index,value in cuts if width==index]
        check(name+'_exact_clock',clock==w['clock'])
        endpoints.append({'endpoint':name,'rows':len(rows),'literal_edges':len(edges),'prefix_claims':len(prefix),'carry_claims':len(cuts),'clock':clock,'first_hit':final})
    check('earlier_literal_suffix_binding','exact ⟨h.1, h.2.1, h.2.2, first_literal_steps.2⟩' in s)
    check('first_canonical_from_finite','exact hd ⟨i, hi⟩' in s and 'rw [first_orbit_rows t]' in s)
    check('earlier_canonical_from_finite','rw [earlier_orbit_rows t]' in s)
    result={'status':'PASS_STATIC_CONTRACT','native_invocations':0,'external_writes':0,
        'source_sha256':sha(SOURCE),'audit_sha256':sha(AUDIT),'foundation_sha256':sha(FOUNDATION),
        'witness_sha256':{'first8':sha(first_path),'first10':sha(earlier_path)},
        'checks_passed':len(CHECKS),'findings':[],'endpoints':endpoints,'checks':CHECKS,
        'limitation':'Static source/data review only. Lean compilation, same-object replay, and imported type/axiom acceptance remain pending.'}
    (ROOT/'SeventeenBranchControl.independent-review.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps({k:result[k] for k in ['status','checks_passed','findings','endpoints']},indent=2))

if __name__=='__main__': main()
