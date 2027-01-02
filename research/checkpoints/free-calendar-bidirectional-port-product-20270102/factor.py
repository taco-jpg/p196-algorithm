import numpy as np
import sys, os
A=np.loadtxt('/tmp/core4.txt',dtype=np.int64,usecols=(0,1,5,6));G=A[:,2:4];ports=A[:,1];nc=len(A)
i,j=map(int,sys.argv[1:]);p=np.load('/tmp/prefix%d.npz'%i);s=np.load('/tmp/restricted%d.npz'%j)
pc,ph=p['cent'],p['head'];sc,sh=s['cent'],s['head'];a=np.bincount(pc,minlength=nc);b=np.bincount(sc,minlength=nc);cs=np.flatnonzero(a*b);pa=np.r_[0,np.cumsum(a)];sa=np.r_[0,np.cumsum(b)];off=np.r_[0,np.cumsum(a*b)];n=int(off[-1]);assert n<2**31
print('factor join',i,j,'nodes',n,'core',len(cs),flush=True)
rev=np.zeros(len(sh),dtype=np.int64)
for t in range(j):rev+=((sh//19**t)%19)*19**(j-1-t)
for c in cs:rev[sa[c]:sa[c+1]].sort()
next=np.full(n,-1,dtype=np.int32);edges=0;guard=0

def norm(h,k,carry,reverse=False):
 c=np.full(len(h),carry,dtype=np.int8);D=np.zeros(len(h),dtype=np.int64);inner=None
 for t in (reversed(range(k)) if reverse else range(k)):
  q=((h//19**t)%19).astype(np.int8);x=q+c;d=x%10;c=x//10;D+=d.astype(np.int64)*19**t
  if t==k-1:inner=d
 return D,c,inner

def match(target,values):
 ix=np.searchsorted(target,values);ok=ix<len(target);ok[ok]&=target[ix[ok]]==values[ok];return ix,ok
for c in cs:
 P=ph[pa[c]:pa[c+1]];S=rev[sa[c]:sa[c+1]];ns=len(S);bb=int(ports[c]);LA,l,_=norm(P,i,0);SB,v,inner=norm(S,j,1-bb,True)
 for vv in (0,1):
  PB,g,z=norm(P,i,vv,True)
  for ll in (0,1):
   SD,bl,_=norm(S,j,ll)
   for gg in (0,1):
    cc=int(G[c,gg]);pi=np.flatnonzero((l==ll)&(g==gg));si=np.flatnonzero((v==vv)&(bl==bb)&((inner==9*bb) if gg else True))
    if cc<0 or not len(pi) or not len(si):continue
    guard+=len(pi)*len(si)
    if not a[cc] or not b[cc]:continue
    TP=ph[pa[cc]:pa[cc+1]];TS=rev[sa[cc]:sa[cc+1]]
    py=LA[pi]+((PB[pi]*19)%19**i+1 if gg else PB[pi]);pj,ok=match(TP,py);pi=pi[ok];pj=pj[ok]
    for zz in (range(10) if gg else (0,)):
     m=(z[pi]==zz) if gg else np.ones(len(pi),dtype=bool);pp=pi[m];pt=pj[m]
     if not len(pp):continue
     sy=SD[si]+((SB[si]*19)%19**j+zz if gg else SB[si]);sj,ok=match(TS,sy);ss=si[ok];st=sj[ok]
     if not len(ss):continue
     edges+=len(pp)*len(ss)
     for start in range(0,len(pp),max(1,1000000//len(ss))):
      end=min(len(pp),start+max(1,1000000//len(ss)));src=off[c]+pp[start:end,None]*ns+ss[None,:];dst=off[cc]+pt[start:end,None]*len(TS)+st[None,:];next[src]=dst
assert edges==np.count_nonzero(next>=0)
print('guard valid',guard,'edges',edges,flush=True)
next.tofile('/tmp/next.bin')
