"""Search one-letter substitutions that preserve all depth-six states."""
import sys
import hashlib
import numpy as np
import json
from strip import *

def loadfilter(filename):
    with open(filename,'rb') as f:
        assert hashlib.file_digest(f,'sha256').hexdigest()=='4d731ed518e02e5acb73c5c44784ea4722b25036d23d4f910d466c1039f7c708'
    return np.fromfile(filename,dtype=np.int32,sep=' ')[1:].reshape(-1,20)[:,1:]

def arrival(f,w):
    s=0
    for j,x in enumerate(w[0]):
        if f[s,x]==165: return j,int(s)
        s=f[s,x]
    return None

def variants(f,w,keep):
    r=arrival(f,w)
    if not r: return
    j,q=r
    if j<keep: return
    p,c=w
    for x in range(0 if j else 1,19):
        if f[q,x]==165 and p[j]!=x:
            yield (p[:j]+[x]+p[j+1:],c),[j,int(q),p[j],x]

def hits(w,horizon):
    n=decode(w)
    for k in range(1,horizon+1):
        n+=int(str(n)[::-1])
        if str(n)==str(n)[::-1]: return (k,n)
    return None

def direct(f,cap,depth):
    for t,w in enumerate(actual(cap)):
        for v,r in variants(f,w,0):
            h=hits(v,depth)
            if h:
                yield [t,r,h]

if __name__=='__main__':
    f=loadfilter(sys.argv[1])
    a=list(direct(f,180,60))
    print('direct',len(a),a[:6],sorted(a,key=lambda x:-x[1][0])[:4])
