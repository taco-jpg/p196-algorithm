#!/usr/bin/env python3
"""Exact template-cycle discovery, using the repository's existing two-counter oracle.

No finite orbit survival is reported as a result. A hit must be a full symbolic
pairword return with a nondepleting affine counter map (permutation allowed).
"""
import argparse, collections, importlib.util, json, os, sys, time
from fractions import Fraction
from pathlib import Path
_pre=argparse.ArgumentParser(add_help=False)
def _default_repo():
    for candidate in Path(__file__).resolve().parents:
        if (candidate/'calculation/new_structures/bands/affine-corridors/two-counter-carry-engine/affine_rle.py').is_file():
            return str(candidate)
    return str(Path.cwd())
_pre.add_argument('--repo',default=os.environ.get('P196_REPO_ROOT',_default_repo()))
_early,_unused=_pre.parse_known_args()
ROOT=Path(_early.repo).resolve()
spec=importlib.util.spec_from_file_location('p196_affine',ROOT/'calculation/new_structures/bands/affine-corridors/two-counter-carry-engine/affine_rle.py')
aff=importlib.util.module_from_spec(spec);sys.modules[spec.name]=aff;spec.loader.exec_module(aff)
L,ONE=aff.L,aff.ONE

def digits(a):return list(map(int,str(a['A']).zfill(a['m'])[::-1]))
def literals(xs):return [(v,ONE)for v in xs]
def source(a,b,u,v,minimum,scale=9):
    # Independent coordinates A,B give physical gaps scale*(A+B), scale*B.
    low=literals(digits(a))+[(u,L(0,scale,scale))]+literals(digits(b))+[(v,L(0,0,scale))]+literals([1])
    low=aff.cat(low,minimum,minimum)
    high=[(9-x,n)for x,n in low]
    src=aff.cat(low+high,minimum,minimum)
    return aff.paired(src,minimum,minimum)[0]

def signature(w,swap=False):return tuple((v,n.b,n.a)if swap else (v,n.a,n.b)for v,n in w)
def shift_relation(old,new,swap=False):
    eq=[]
    for (_,s),(_,t)in zip(old,new):
        # old(M',N')=new(M,N), M'=N+da,N'=M+db if swapped.
        a,b=s.a,s.b
        if (t.a,t.b)!=((b,a)if swap else(a,b)):return None
        eq.append((a,b,t.c-s.c))
    piv=None
    for a,b,c in eq:
        if a or b:
            if piv is None:piv=(a,b,c)
            elif piv[0]*b-piv[1]*a:
                x,y,z=piv;det=x*b-y*a
                da=Fraction(z*b-y*c,det);db=Fraction(x*c-z*a,det)
                if all(a*da+b*db==c for a,b,c in eq):return da,db
                return None
        elif c:return None
    return None

def encoded(w):return [[v,list(n.tup())]for v,n in w]
def scan(meta,initial,steps,minimum,maxruns):
    seen={};w=initial;hist=[]
    for t in range(steps+1):
        sig=signature(w)
        for swap in (False,True):
            lookup=signature(w,swap)
            for previous in seen.get(lookup,[]):
                a,b=shift_relation(hist[previous],w,swap)or(None,None)
                if a is None:continue
                # Integer parameters are the certified language. Fractional
                # displacements need a separate residue-language proof.
                if a.denominator!=1 or b.denominator!=1:continue
                gain=(a+b>0)if swap else(a>=0 and b>=0 and a+b>0)
                if gain:
                    # Swap T(A,B)=(B+a,A+b): start in D0 below, use D1=T(D0),
                    # then T^2 adds a+b to BOTH counters and stays in D0.
                    domain={'A_min':minimum+max(0,-int(b)),
                            'B_min':minimum+max(0,-int(a))}if swap else {'A_min':minimum,'B_min':minimum}
                    return {'candidate':meta,'start':previous,'period':t-previous,
                            'swap':swap,'delta':[str(a),str(b)],'minimum':minimum,
                            'initial_counter_domain':domain,
                            'invariant_macroperiod':(2 if swap else 1)*(t-previous),
                            'macro_drift':[int(a+b),int(a+b)]if swap else[int(a),int(b)],
                            'start_word':encoded(hist[previous]),'end_word':encoded(w)}
        seen.setdefault(sig,[]).append(t);hist.append(w)
        if t==steps:return 'no_cycle_within_template_bound'
        if len(w)>maxruns:return 'run_bound'
        try:
            w,pal,d=aff.symbolic_step(w,10,minimum,minimum)
        except (ValueError,AssertionError):return 'nonuniform_or_threshold'
        if pal:return 'palindrome'

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--repo',default=str(ROOT));ap.add_argument('--steps',type=int,default=80);ap.add_argument('--min',type=int,default=1000);ap.add_argument('--runs',type=int,default=400);ap.add_argument('--digits',default='0,9');ap.add_argument('--limit',type=int,default=0);ap.add_argument('--skip',type=int,default=0)
    args=ap.parse_args();rows=json.load(open(ROOT/'calculation/new_structures/dynamics/repunit-quotients/complement-piston/renewal_events.json'))['events'];uniq={}
    for row in rows:
        ds=digits(row);key=tuple(x-y for x,y in zip(ds,ds[::-1]));uniq.setdefault(key,row)
    vals=list(map(int,args.digits.split(',')));count=collections.Counter();start=time.time();n=0
    for a in uniq.values():
      for b in uniq.values():
       for u in vals:
        for v in vals:
         meta={'defects':[a,b],'gap_digits':[u,v]};n+=1
         if n<=args.skip:continue
         try:w=source(a,b,u,v,args.min)
         except (ValueError,AssertionError):count['source_nonuniform']+=1;continue
         result=scan(meta,w,args.steps,args.min,args.runs)
         if isinstance(result,dict):
             print('CANDIDATE',json.dumps(result),flush=True)
             Path(__file__).with_name('candidate.json').write_text(json.dumps(result,indent=2))
             return
         count[result]+=1
         if n%100==0:print(json.dumps({'templates':n,'outcomes':count,'seconds':round(time.time()-start,2)}),flush=True)
         if args.limit and n>=args.limit:return
    print(json.dumps({'finished':True,'templates':n,'outcomes':count,'seconds':round(time.time()-start,2)}),flush=True)
if __name__=='__main__':main()
