"""Generate checked rows and branch contradictions from the recorded six cases."""
import sys
import json
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'adjacent'))
from verify import step,fold,realize

prefix='P196.Automata.Actual196.FoldedDFA.FortyFiveStateLowerBound.'
preamble="""
namespace Fusion196.FortyFive
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

"""
footer='\nend Fusion196.FortyFive\n'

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

def generate(plan,dest):
    out=Path(dest)
    out.mkdir(parents=True,exist_ok=True)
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

    for key,case in sorted(json.loads(Path(plan).read_text()).items()):
        chosen,fresh=key.split('_')
        basis='(basis '+pair(fresh)+' '+pair(chosen)+')'
        module=key.replace('_','').capitalize()
        imports=[]
        self_rows={}
        for p,row in case['rows'].items():
            opts='['+', '.join(map(pair,row['options']))+']'
            table=',\n  '.join(row_trace(p,q,row['edges'][q]) for q in case['basis'][-1:-4:-1]+case['basis'][:-3] if q in row['edges'])
            label=module+p.capitalize()
            imports.append(label)
            self_rows[p]=label
            text=f"""def traces{label} : List Trace := [
  {table}]

theorem traces{label}_checked :
    testRow starts {pair(p)} (excluding {basis} {opts}) traces{label} = true := by
  decide +kernel

theorem options{label} {{N : Nat}} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) {basis}) :
    ∃ q ∈ ({opts} : List P), M.run M.start {pair(p)} = M.run M.start q :=
  covers M hN _ (by decide +kernel) hb _ _
    (Fusion196.row_sound M hc hs _ (starts_accepted M hc hseed) _ _ _ traces{label}_checked)
"""
            write(label,['Core'],text)
        leaf_defs=[]
        proof=[]
        env={('m','pip'):'hm'} if chosen=='fc' else {}
        def pick(p):
            return 'options'+self_rows[p]+' M hc hs hseed hN hb'
        def branches(p,qs,indent,path):
            a=' '*indent
            eq='eq'+path
            mem='mem'+path
            q='q'+path
            proof.append(f'{a}obtain ⟨{q}, {mem}, {eq}⟩ := '+pick(p))
            if len(qs)==1:
                proof.append(f'{a}have {q}Eq := List.mem_singleton.mp {mem}')
                proof.append(f'{a}rw [{q}Eq] at {eq}')
            else:
                proof.append(f'{a}simp only [List.mem_cons, List.not_mem_nil, or_false] at {mem}')
                proof.append(f'{a}rcases {mem} with '+' | '.join('rfl' for _ in qs))
            return eq
        for i,(p,row) in enumerate(case['rows'].items()):
            if len(row['options'])==1:
                q,=row['options']
                env[p,q]=branches(p,[q],2,'Fixed'+str(i))
        def emit_tree(tree,indent,env,tag):
            a=' '*indent
            if isinstance(tree,dict):
                p,children=next(iter(tree.items()))
                qs=case['rows'][p]['options']
                eq=branches(p,qs,indent,tag)
                for i,q in enumerate(qs):
                    proof.append(a+'·')
                    emit_tree(children[q],indent+2,env|{(p,q):eq},tag+str(i))
                return
            index,ops,pal=tree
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
            assert check_pal(u)==pal
            label=module+tag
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
        emit_tree(case['tree'],2,env,'Root')
        extra='\n    (hm : M.run M.start [12] = M.run M.start [15,8,15])' if chosen=='fc' else ''
        conclusion=f"""theorem case{module} {{N : Nat}} (M : DFA N) (hc : Closed M) (hs : Safe M)
    (hseed : M.accepts ⟨[7], some 18⟩) (hN : N ≤ 44)
    (hb : List.Pairwise (sep M) {basis}){extra} : False := by
"""
        write(module,imports,'\n'.join(leaf_defs)+conclusion+'\n'.join(proof)+'\n')
        names.append(module)
    print('Six cases and fourteen separation rows regenerated with independent decimal arithmetic.')

if __name__=='__main__':
    generate(*sys.argv[1:])
