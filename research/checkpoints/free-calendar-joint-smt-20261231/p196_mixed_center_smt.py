#!/usr/bin/env python3
"""P53 direct-center SMT, mixed temporal blocks. No imposed 24-row repetition.
Requires system libz3, no Python bindings. All arithmetic uses 5-bit words;
range constraints guarantee that physical sums never wrap modulo 32.
UNSAT is only for specified cap width and clock; UNKNOWN is not UNSAT.
"""
import ctypes as C, ctypes.util, re, argparse, time
G0=(1,0,0,0)*6
L0=(1,0,0,1,0,1,0,1,1,0,1,0)*2
lib=C.CDLL(ctypes.util.find_library('z3') or 'libz3.so.4')
def api(n,rest,*args):
 f=getattr(lib,n);f.restype=rest;f.argtypes=args;return f
P=C.c_void_p;S=C.c_char_p;I=C.c_int
mkcfg=api('Z3_mk_config',P);delcfg=api('Z3_del_config',None,P)
mkctx=api('Z3_mk_context',P,P);delctx=api('Z3_del_context',None,P)
evalstr=api('Z3_eval_smtlib2_string',S,P,S)
def num(x):return f'(_ bv{x} 5)'
def plus(*x):
 if not x:return num(0)
 r=x[0]
 for a in x[1:]:r=f'(bvadd {r} {a})'
 return r
def eq(a,b):return f'(= {a} {b})'
def le(a,b):return f'(bvule {a} {num(b)})'
def build(m,ep,w,timeout):
 G=G0*m;L=L0*m;T=len(G);p=[ep]
 for g in G:p.append(p[-1]^g)
 p=p[:-1];sh=[a*b for a,b in zip(p,G)]
 lines=['(set-logic QF_BV)',f'(set-option :timeout {timeout})']
 def ass(s):lines.append('(assert '+s+')')
 def var(s,limit):lines.append(f'(declare-fun {s} () (_ BitVec 5))');ass(le(s,limit));return s
 def q(t,i):return f'q_{t}_{i}'
 def a(t,i):return f'a_{t}_{i}'
 def b(t,i):return f'b_{t}_{i}'
 def l(t,i):return num(L[t]) if i==0 else f'l_{t}_{i}'
 def h(t,i):return num(1-L[t]) if i==0 else f'h_{t}_{i}'
 def c(t):return f'c_{t}'
 def d(t):return f'd_{t}'
 def ten(x):return f'(bvmul {num(10)} {x})'
 for t in range(T):
  for i in range(w):var(q(t,i),18);var(a(t,i),9);var(b(t,i),9)
  for i in range(1,w+1):var(l(t,i),1);var(h(t,i),1)
  if p[t]:var(c(t),9);var(d(t),9)
 for t in range(T):
  n=(t+1)%T
  for i in range(w):
   ass(eq(plus(q(t,i),l(t,i)),plus(a(t,i),ten(l(t,i+1)))))
   ass(eq(plus(q(t,i),h(t,i+1)),plus(b(t,i),ten(h(t,i)))))
   if not G[t]:out=plus(a(t,i),b(t,i))
   elif not sh[t]:out=plus(a(t,i),b(t,i-1) if i else num(9*L[t]))
   else:out=plus(b(t,i),a(t,i+1) if i+1<w else d(t))
   ass(eq(q(n,i),out))
  if sh[t] and w:ass(eq(a(t,0),num(9*(1-L[t]))))
  if not p[t]:
   ass(eq(l(t,w),h(t,w)))
   if G[t]:ass(eq(c(n),b(t,w-1) if w else num(9*L[t])))
  else:
   ass(eq(plus(c(t),c(t),l(t,w)),plus(d(t),ten(h(t,w)))))
   if not G[t]:ass(eq(c(n),d(t)))
   elif not w:ass(eq(d(t),num(9*(1-L[t]))))
 lines.append('(check-sat)')
 return '\n'.join(lines),p,G,L

def solve(m,ep,w,timeout):
 smt,p,G,L=build(m,ep,w,timeout);cfg=mkcfg();ctx=mkctx(cfg);delcfg(cfg)
 t=time.monotonic();r=evalstr(ctx,smt.encode()).decode().strip();dt=time.monotonic()-t
 print(m,ep,w,r,round(dt,3),flush=True)
 if r=='sat':
  vars=[f'q_{t}_{i}' for t in range(len(G)) for i in range(w)]+[f'c_{t}' for t in range(len(G)) if p[t]]
  values=evalstr(ctx,('(get-value ('+' '.join(vars)+'))').encode()).decode();print(values,flush=True)
  # Save exact values for independent forward replay, not sufficient alone to assert an exterior exists.
  open(f'/mnt/data/p53_cap_m{m}_ep{ep}_w{w}.smt2','w').write(smt+'\n(get-value ('+' '.join(vars)+'))\n')
  open(f'/mnt/data/p53_cap_m{m}_ep{ep}_w{w}.model','w').write(values)
 delctx(ctx);return r
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--multiple',type=int,default=2);ap.add_argument('--ep',type=int,default=0);ap.add_argument('--max-width',type=int,default=12);ap.add_argument('--min-width',type=int,default=0);ap.add_argument('--timeout',type=int,default=2000);args=ap.parse_args()
 for w in range(args.min_width,args.max_width+1):
  if solve(args.multiple,args.ep,w,args.timeout)=='sat':break
