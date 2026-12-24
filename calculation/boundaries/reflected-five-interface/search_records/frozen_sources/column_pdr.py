#!/usr/bin/env python3
"""Exact unbounded-width reachability of a temporally closed decimal column.

One Horn transition appends one exterior coefficient column.  This is an
independent encoding of the published column equations, not a new theorem.
SAT needs an extracted physical path and Lean checking; UNKNOWN proves nothing.
"""
import argparse,json,time
from pathlib import Path
import z3

def ground_interfaces(answer):
    """Retain ground Reach terms in proof postorder; no path claim is made."""
    seen_nodes=set();seen_values=set();found=[]
    def visit(e):
        if e.get_id() in seen_nodes:return
        seen_nodes.add(e.get_id())
        if z3.is_quantifier(e):return
        for a in e.children():visit(a)
        if z3.is_app(e) and e.decl().name()=='Reach' and e.num_args() in (4,5):
            args=e.children()
            if all(z3.is_bv_value(v) for v in args[:3]) and (z3.is_true(args[3]) or z3.is_false(args[3])):
                if len(args)==5 and not z3.is_bv_value(args[4]):return
                v=tuple([x.as_long() for x in args[:3]]+[z3.is_true(args[3])]+([args[4].as_long()] if len(args)==5 else []))
                if v not in seen_values:seen_values.add(v);found.append(list(v))
    visit(answer);return found

def answer_script(answer):
    """Complete parseable SMT2; Python pretty-printing truncates large models."""
    declarations={};seen=set()
    def visit(e):
        if e.get_id() in seen:return
        seen.add(e.get_id())
        if z3.is_quantifier(e):visit(e.body());return
        if not z3.is_app(e):return
        if e.decl().kind()==z3.Z3_OP_UNINTERPRETED:
            declarations[e.decl().get_id()]=e.decl().sexpr()
        for child in e.children():visit(child)
    visit(answer)
    return '\n'.join(declarations.values())+'\n(assert '+answer.sexpr()+')\n'

def recover_column(source,target,T,first=False,clock=None,safety_phases=None):
    """Independent integer replay of one interface edge, trying19 coefficients."""
    c,d,r=source[:3];cn,dn,rn=target[:3]
    g=[int(t%4==0) for t in range(T)] if clock is None else list(map(int,clock))
    assert len(g)==T and all(v in (0,1) for v in g)
    growth_index={t:j for j,t in enumerate(t for t in range(T) if g[t])}
    for x0 in range(1 if first else 0,19):
        x=x0;xs=[];ok=True
        for t in range(T):
            if first and x==0:ok=False;break
            xs.append(x);lo=x+((c>>t)&1);hi=x+((dn>>t)&1)
            if lo//10 != ((cn>>t)&1) or hi//10 != ((d>>t)&1):ok=False;break
            if g[t]:
                j=growth_index[t]
                if hi%10 != ((rn>>(4*j))&15):ok=False;break
                partner=(r>>(4*j))&15
                if partner>9:ok=False;break
            else:partner=hi%10
            x=lo%10+partner
            if not 0<=x<=18:ok=False;break
        if ok and x==x0:
            if len(source)==5 or len(target)==5:
                assert len(source)==len(target)==5 and safety_phases is not None
                witness=sum(1<<j for j,t in enumerate(safety_phases) if xs[t]>=10)
                if target[4] != source[4] | witness:continue
            return xs
    return None

def window_guard(c,d,r,T,w,port):
    """Existing sound A_w ∩ target-co-reachability window restriction."""
    from filter_sat import bdd_for_target,target_distance
    assert len(port)==8
    roots=[]
    for s in range(T):
        _,maxd,_=target_distance(w,s%8,port)
        bdd=bdd_for_target(w,s%8,port,maxd)
        ts=[(s+j)%T for j in range(w)]
        inputs=[z3.Extract(t,t,c)==1 for t in ts]+[z3.Extract(t,t,d)==1 for t in ts]
        for t in ts:
            if t%4==0:inputs.extend(z3.Extract(t+b,t+b,r)==1 for b in range(4))
        vals=[z3.BoolVal(False),z3.BoolVal(True)]
        for depth,lo,hi in bdd['nodes']:
            vals.append(z3.If(inputs[bdd['order'][depth]],vals[hi],vals[lo]))
        roots.append(vals[bdd['root']])
    return z3.And(*roots)

def encode_target(clock,low_target,high_target,lag_target,seconds,windows=0,window_port=None,safety_phases=None,no_query_transforms=False):
    """Build one exact decimal exterior target, with arbitrary binary clock.

    low_target/high_target have one0/1 entry per time phase. lag_target is
    either the growth-only list in increasing phase order, or a full-period
    list whose nongrowth entries are ignored. No complementary-carry condition
    is imposed. Returns(fp,ground_query,metadata), without starting a query.
    """
    g=list(map(int,clock));T=len(g)
    assert T>0 and all(v in (0,1) for v in g)
    growth=[t for t in range(T) if g[t]];n=len(growth)
    assert n>0,'at least one growth phase is required'
    growth_index={t:j for j,t in enumerate(growth)}
    low_target=list(map(int,low_target));high_target=list(map(int,high_target))
    assert len(low_target)==T and len(high_target)==T
    assert all(v in (0,1) for v in low_target+high_target)
    lag_target=list(lag_target)
    if len(lag_target)==T:lag_target=[lag_target[t] for t in growth]
    assert len(lag_target)==n
    lag_target=list(map(int,lag_target));assert all(0<=v<=9 for v in lag_target)
    safety_phases=[] if safety_phases is None else list(map(int,safety_phases))
    assert len(safety_phases)==len(set(safety_phases))
    assert all(0<=t<T and g[t]==0 for t in safety_phases)
    nf=len(safety_phases)
    C=z3.BitVecSort(T);R=z3.BitVecSort(4*n);B=z3.BoolSort()
    Reach=z3.Function('Reach',C,C,R,B,z3.BitVecSort(nf),B) if nf else z3.Function('Reach',C,C,R,B,B)
    fp=z3.Fixedpoint();fp.set(engine='spacer',timeout=int(1000*seconds))
    if no_query_transforms:
        fp.set(**{'xform.slice':False,'xform.inline_eager':False,'xform.inline_linear':False,'xform.coi':False,
          'xform.compress_unbound':False,'xform.subsumption_checker':False,'xform.tail_simplifier_pve':False,'validate':True})
    fp.register_relation(Reach)
    c,d,c1,d1=[z3.BitVec(s,T) for s in ['c','d','c_next','d_next']]
    r,r1=[z3.BitVec(s,4*n) for s in ['r','r_next']]
    started=z3.Bool('started')
    x=[z3.BitVec('x'+str(t),5) for t in range(T)]
    fp.declare_var(c,d,r,c1,d1,r1,started,*x)
    if nf:
        seen=z3.BitVec('seen',nf);seen1=z3.BitVec('seen_next',nf);fp.declare_var(seen,seen1)
    def bit(v,t):return z3.ZeroExt(4,z3.Extract(t,t,v))
    constraints=[]
    for t in range(T):
        ci=bit(c,t);di=bit(d,t);cn=bit(c1,t);dn=bit(d1,t)
        # Five-bit subtraction underflow is22..31, hence excluded by <=9.
        # These bounded residues are exactly decimal carry normalization.
        lo=x[t]+ci-10*cn;hi=x[t]+dn-10*di
        constraints += [z3.ULE(x[t],18),z3.ULE(lo,9),z3.ULE(hi,9)]
        if g[t]:
            j=growth_index[t];rin=z3.ZeroExt(1,z3.Extract(4*j+3,4*j,r))
            rout=z3.ZeroExt(1,z3.Extract(4*j+3,4*j,r1))
            constraints += [z3.ULE(rin,9),rout==hi]
            partner=rin
        else:partner=hi
        constraints.append(x[(t+1)%T]==lo+partner)
    rootc=0;rootd=sum(1<<t for t in growth);rootr=sum(1<<(4*j) for j in range(n))
    canonical=z3.And(*[v!=0 for v in x])
    if nf:
        witnessed=z3.BitVecVal(0,nf)
        for j,t in enumerate(safety_phases):
            witnessed=witnessed|z3.If(z3.UGE(x[t],10),z3.BitVecVal(1<<j,nf),z3.BitVecVal(0,nf))
        constraints.append(seen1==seen|witnessed)
    if windows:
        assert g==[int(t%4==0) for t in range(T)] and T%8==0 and window_port is not None
        constraints.append(window_guard(c1,d1,r1,T,windows,window_port))
    root_args=[z3.BitVecVal(rootc,T),z3.BitVecVal(rootd,T),z3.BitVecVal(rootr,4*n),z3.BoolVal(False)]
    source_args=[c,d,r,started];next_args=[c1,d1,r1,z3.BoolVal(True)]
    if nf:root_args.append(z3.BitVecVal(0,nf));source_args.append(seen);next_args.append(seen1)
    fp.rule(Reach(*root_args))
    fp.rule(Reach(*next_args),z3.And(Reach(*source_args),*constraints,z3.Or(started,canonical)))
    goalc=sum(low_target[t]<<t for t in range(T));goald=sum(high_target[t]<<t for t in range(T))
    goalr=sum(lag_target[j]<<(4*j) for j in range(n))
    goal_args=[z3.BitVecVal(goalc,T),z3.BitVecVal(goald,T),z3.BitVecVal(goalr,4*n),z3.BoolVal(True)]
    if nf:goal_args.append(z3.BitVecVal((1<<nf)-1,nf))
    goal=Reach(*goal_args)
    return fp,goal,dict(period=T,clock=''.join(map(str,g)),low_target=low_target,high_target=high_target,lag_target=lag_target,
      root=[rootc,rootd,rootr],target=[goalc,goald,goalr],state_bits=2*T+4*n+1+nf,window_guard=windows,safety_phases=safety_phases,no_query_transforms=no_query_transforms)

def encode(T,port,seconds,windows=0,no_query_transforms=False):
    assert T>0 and T%4==0 and T%len(port)==0
    g=[int(t%4==0) for t in range(T)];e=[int(port[t%len(port)]) for t in range(T)]
    fp,goal,out=encode_target(g,e,[1-v for v in e],[9*e[t] for t in range(T) if g[t]],seconds,windows,port,no_query_transforms=no_query_transforms)
    out['port']=port
    return fp,goal,out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--period',type=int,default=72)
    ap.add_argument('--port',default='01000101');ap.add_argument('--seconds',type=int,default=600);ap.add_argument('--out',required=True)
    ap.add_argument('--windows',type=int,choices=[0,4,6],default=0)
    ap.add_argument('--target',help='JSON with clock and low/high/lag target arrays')
    ap.add_argument('--no-query-transforms',action='store_true')
    a=ap.parse_args()
    if a.target:
        assert a.windows==0
        data=json.loads(Path(a.target).read_text())
        low=data['low_target'] if 'low_target' in data else data['low']
        high=data['high_target'] if 'high_target' in data else data['high']
        lag=data['lag_target'] if 'lag_target' in data else data['lag']
        phases=data['safety_phases'] if 'safety_phases' in data else data.get('exterior_guard_phases',data.get('missing_safety_phases',[]))
        fp,goal,out=encode_target(data['clock'],low,high,lag,a.seconds,safety_phases=phases,no_query_transforms=a.no_query_transforms)
        out['target_file']=str(Path(a.target).resolve())
    else:fp,goal,out=encode(a.period,a.port,a.seconds,a.windows,a.no_query_transforms)
    prefix=Path(a.out).with_suffix('');prefix.with_suffix('.smt2').write_text(fp.sexpr()+'\n(query '+goal.sexpr()+')\n')
    prefix.with_suffix('.rules.smt2').write_text('\n'.join(rule.sexpr() for rule in fp.get_rules())+'\n')
    t=time.monotonic()
    try:res=fp.query(goal);out['status']=str(res)
    except z3.Z3Exception as exc:out['status']='unknown';out['exception']=str(exc)
    out['seconds']=time.monotonic()-t;out['statistics']=str(fp.statistics())
    if out['status']!='unknown':
        answer=fp.get_answer()
        prefix.with_suffix('.answer.txt').write_text(str(answer)+'\n')
        prefix.with_suffix('.answer.smt2').write_text(answer_script(answer))
        out['answer_file']=str(prefix.with_suffix('.answer.smt2'))
        out['answer_complete']=True
        out['answer_chars']=len(answer.sexpr())
        if out['status']=='unsat':
            try:
                cover=fp.get_cover_delta(-1,goal.decl())
                prefix.with_suffix('.cover.sexpr').write_text(cover.sexpr()+'\n')
                out['cover_file']=str(prefix.with_suffix('.cover.sexpr'))
            except z3.Z3Exception as exc:out['cover_error']=str(exc)
        if out['status']=='sat':
            out['ground_interfaces']=ground_interfaces(answer)
            out['extraction_status']='raw proof interfaces only; physical path still needs reconstruction'
    else:
        try:out['reason']=fp.reason_unknown()
        except z3.Z3Exception:pass
    Path(a.out).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)
if __name__=='__main__':main()
