"""Rebuild all generated Lean modules and independently evaluate the decimal traces."""
import sys
import json
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'adjacent'))
from verify import step,fold,realize

prefix='P196.Automata.Actual196.FoldedDFA.FortySixStateLowerBound.'
preamble="""
namespace Fusion196.FortySix
open Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

"""
footer='\nend Fusion196.FortySix\n'

def pair(s):
    return '['+','.join(str(ord(c)-97) for c in s)+']'

def word(s):
    center='none' if s[-1]=='A' else 'some '+str(2*(ord(s[-1])-66))
    return '⟨'+pair(s[:-1])+', '+center+'⟩'

def number(s):
    if len(s)>1:
        return realize(s)
    n=ord(s)-66
    assert n>0 and fold(n)==s
    return n

def advance(w):
    return fold(step(number(w)))

def check_pal(w):
    n=step(number(w))
    assert str(n)==str(n)[::-1]
    return str(n)

def generate(previous,dest):
    out=Path(dest)
    out.mkdir(parents=True,exist_ok=True)
    here=Path(__file__).resolve().parent
    old=Path(previous)
    plan=json.loads((here.parent/'fifth-state/plan.json').read_text())
    trees=json.loads((here/'trees.json').read_text())
    rows=json.loads((here/'rows.json').read_text())
    assert set(plan)==set(trees)
    names=[]
    orbit=[196]
    for _ in range(95):
        orbit.append(step(orbit[-1]))
    actual=[fold(n) for n in orbit]

    def write(name,imports,text):
        (out/(name+'.lean')).write_text(''.join('import '+prefix+m+'\n' for m in imports)
                                       +preamble+text+footer)

    def row_trace(p,q,d):
        t,ops=d.split(':')
        first=actual[int(t)]
        u=first
        items=[]
        for op in ops:
            if op=='F':
                u=advance(u)
                items.append('.f '+word(u))
            else:
                assert op in 'LR'
                aa,bb=(p,q) if op=='L' else (q,p)
                assert u.startswith(aa)
                tail=u[len(aa):]
                u=bb+tail
                items.append('.'+op.lower()+' '+word(tail))
        check_pal(u)
        return '('+word(first)+', ['+', '.join(items)+'])'


    for p,row in rows.items():
        label=p.capitalize()
        if p in ('hohcd','l','hq'):
            text=f'''private theorem join{label} {{ps qs : List P}} {{us vs : List Trace}}
    (a : testRow starts {pair(p)} ps us = true)
    (b : testRow starts {pair(p)} qs vs = true) :
    testRow starts {pair(p)} (ps ++ qs) (us ++ vs) = true := by
  induction ps generalizing us with
  | nil =>
    cases us with
    | nil => exact b
    | cons => simp [testRow] at a
  | cons v ws ih =>
    cases us with
    | nil => simp [testRow] at a
    | cons u rest =>
      rcases u with ⟨w,ms⟩
      simp only [List.cons_append, testRow, Bool.and_eq_true] at a ⊢
      exact ⟨a.1, ih a.2⟩

'''
            keys=list(row)
            parts=[]
            for i in range(0,len(keys),8):
                group=keys[i:i+8]
                name=label+str(i//8)
                parts.append(name)
                banned='['+', '.join(map(pair,group))+']'
                table=',\n  '.join(row_trace(p,q,row[q]) for q in group)
                text+=f'''def banned{name} : List P := {banned}
def direct{name} : List Trace := [
  {table}]

theorem direct{name}_checked :
    testRow starts {pair(p)} banned{name} direct{name} = true := by
  decide +kernel

'''
            for prefix_name,typ in [('banned','P'),('direct','Trace')]:
                text+='def '+prefix_name+label+' : List '+typ+' := '
                text+=' ++ '.join(prefix_name+k for k in parts)+'\n'
            joined='direct'+parts[0]+'_checked'
            for name in parts[1:]:
                joined='(join'+label+' '+joined+' direct'+name+'_checked)'
            text+=f'''
theorem direct{label}_checked :
    testRow starts {pair(p)} banned{label} direct{label} = true :=
  {joined}
'''
            write('Row'+label,['Core'],text)
            continue
        banned='['+', '.join(map(pair,row))+']'
        table=',\n  '.join(row_trace(p,q,d) for q,d in row.items())
        write('Row'+label,['Core'],f'''def banned{label} : List P := {banned}
def direct{label} : List Trace := [
  {table}]

theorem direct{label}_checked :
    testRow starts {pair(p)} banned{label} direct{label} = true := by
  decide +kernel
''')

    for key,case in sorted(plan.items()):
        chosen,fresh=key.split('_')
        basis='(basis '+pair(fresh)+' '+pair(chosen)+')'
        module=key.replace('_','').capitalize()
        assert set(trees[key])==set(case['rows'])
        previous_case=(old/(module+'.lean')).read_text()
        body=previous_case[previous_case.index('theorem case'+module):].split('\nend Fusion196.FortyFive')[0]
        body=body.replace('theorem case'+module,'theorem finish'+module).replace('N ≤ 44','N ≤ 45')
        imports=[]
        for w,tree in trees[key].items():
            title=module+w.capitalize()
            imports.append('Exclude'+title)
            enlarged='('+pair(w)+' :: '+basis+')'
            reps=case['basis']+[w]
            assert len(set(reps))==len(reps)==45
            env={('m','pip'):'hm'} if chosen=='fc' else {}
            extra='\n    (hm : M.run M.start [12] = M.run M.start [15,8,15])' if chosen=='fc' else ''
            h=' hm' if extra else ''
            opts='['+', '.join(map(pair,case['rows'][w]['options']))+']'
            call='options'+title+' M hc hs hseed hN hb'
            assert call in body
            body=body.replace(call,f'''old_options M _ hb {pair(w)} {opts}
        (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ traces{title}_checked)
        (exclude{title} M hc hs hseed hN{h})''')
            deps=set()
            leaf_defs=[]
            proof=[]

            def emit_tree(tree,indent,env,tag):
                a=' '*indent
                if isinstance(tree,dict):
                    (p,children),=tree.items()
                    qs=list(children)
                    assert p not in reps and qs==[q for q in reps if q not in rows[p]]
                    k=p.capitalize()
                    deps.add('Row'+k)
                    eq,mem,q='eq'+tag,'mem'+tag,'q'+tag
                    opts='['+', '.join(map(pair,qs))+']'
                    proof.append(f'{a}obtain ⟨{q}, {mem}, {eq}⟩ := options45 M hN {enlarged} (by decide +kernel) hb')
                    proof.append(f'{a}  {pair(p)} {opts} banned{k}')
                    proof.append(f'{a}  (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ direct{k}_checked)')
                    proof.append(f'{a}  (by decide +kernel)')
                    if len(qs)==1:
                        proof.append(f'{a}have {q}Eq := List.mem_singleton.mp {mem}')
                        proof.append(f'{a}rw [{q}Eq] at {eq}')
                        emit_tree(children[qs[0]],indent,env|{(p,qs[0]):eq},tag+'a')
                    elif not qs:
                        proof.append(f'{a}simp at {mem}')
                    else:
                        proof.append(f'{a}simp only [List.mem_cons, List.not_mem_nil, or_false] at {mem}')
                        proof.append(f'{a}rcases {mem} with '+' | '.join('rfl' for _ in qs))
                        for i,v in enumerate(qs):
                            proof.append(a+'·')
                            emit_tree(children[v],indent+2,env|{(p,v):eq},tag+str(i))
                    return
                index,ops=tree
                initial=actual[index]
                u=initial
                eqs=[]
                moves=[]
                for op in ops:
                    if len(op)==1:
                        assert op==['F']
                        u=advance(u)
                        moves.append('.forward '+word(u))
                    else:
                        p,q=op
                        assert u.startswith(p)
                        tail=u[len(p):]
                        moves.append('.swap '+pair(p)+' '+pair(q)+' '+word(tail))
                        u=q+tail
                        if (p,q) not in eqs: eqs.append((p,q))
                check_pal(u)
                label=title+tag
                eqlist='['+', '.join('('+pair(p)+','+pair(q)+')' for p,q in eqs)+']'
                move_list='[\n  '+',\n  '.join(moves)+']'
                leaf_defs.append(f"""def eqs{label} : List (P × P) := {eqlist}
def moves{label} : List JointMove := {move_list}
theorem replay{label}_checked : replay eqs{label} {word(initial)} moves{label} = true := by
  decide +kernel
""")
                proof.append(f'{a}have hStart := starts_accepted M hc hseed {word(initial)} (by decide +kernel)')
                proof.append(f'{a}refine replay_sound M hc hs eqs{label} ?_ {word(initial)} moves{label} replay{label}_checked hStart')
                proof.append(f'{a}intro edge hmEdge')
                proof.append(f'{a}simp only [eqs{label}, List.mem_cons, List.not_mem_nil, or_false] at hmEdge')
                proof.append(f'{a}rcases hmEdge with '+' | '.join('rfl' for _ in eqs))
                for p,q in eqs:
                    equality=env[p,q] if (p,q) in env else env[q,p]+'.symm'
                    proof.append(f'{a}· exact {equality}')

            emit_tree(tree,2,env,'Root')
            conclusion=f'''theorem exclude{title} {{N : Nat}} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 45){extra}
    (hb : List.Pairwise (sep M) {enlarged}) : False := by
'''
            write('Exclude'+title,sorted(deps),'\n'.join(leaf_defs)+conclusion+'\n'.join(proof)+'\n')
        write(module,imports,body.rstrip()+'\n')
        names.append(module)
    text=(old/'All.lean').read_text()
    text=text[text.index('theorem any_actual196_invariant'):text.index('end Fusion196.FortyFive')]
    for name in names:
        text=text.replace('case'+name+' M','finish'+name+' M')
    write('All',names,text.replace('45','46').replace('44','45'))
    print('Decimal replay passed for the separation rows and joint branches.')

if __name__=='__main__':
    generate(*sys.argv[1:])
