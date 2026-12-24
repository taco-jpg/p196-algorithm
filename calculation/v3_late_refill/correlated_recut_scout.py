#!/usr/bin/env python3
"""Bounded complete-word correlated-recut scout, not an all-time theorem.
Uses actual mwNextJ and independent decimal reverse-add equality.
All coefficient words, counter debits, and limits are explicit.
"""
import argparse
import hashlib
import json
from pathlib import Path
import full_correlated_trace as d

def frames(J, t, k):
    hits=[]
    for debit in range(min(2,max(0,k-2))+1):
        W=J+d.V(t)*debit
        for r in range(1,(len(W)-1)//2+1):
            S=W[-r:]
            if S[0]==9:
                continue
            j=0
            while len(W)-r-j>0 and W[len(W)-r-j-1]==9:
                j+=1
            start=len(W)-2*r-j
            if j==0 or start<0 or W[start:start+r]!=d.dual(S):
                continue
            P=W[:start]
            assert W==d.correlated(P,j,S)
            A=P+d.dual(S)
            hits.append({'innerDebit':debit,'prefix':P,'neutral':j,'cap':S,
                         'inner':k-debit,'reserve':2*r+j+6*(k-debit)+len(d.C(t)),
                         'outsideLow':d.low(t,P),'junctionLow':d.low(t,A),
                         'rightHigh':d.high(t,S),
                         'actualOpposition':d.low(t,A)+d.high(t,S)==1,
                         'prefixU':P[:len(d.U(t))]==d.U(t)})
    return hits

def check_step(t,J,N,a,an,k,kn):
    old=d.digits(d.mwtm(t,J,a,k))
    nxt=d.digits(d.mwtm(t+1,N,an,kn))
    return old!=old[::-1],d.digits(d.add(old,old[::-1]))==nxt

def run(label,P0,neutral,inner,outer,limit):
    R=d.initial_cap()
    P=d.post_prefix(0,P0)+d.buffer(4)
    J=d.correlated(P,neutral+3,R)
    a,k=outer,inner
    initial={'t':4,'J':J,'outer':a,'inner':k}
    events=[]
    digest=hashlib.sha256()
    first_empty=None
    regained=[]
    for t in range(4,limit+1):
        assert all(0<=x<=18 for x in J)
        cuts=frames(J,t,k)
        digest.update(json.dumps([t,J,a,k],separators=(',',':')).encode())
        if not cuts and first_empty is None:
            first_empty=t
        if cuts:
            events.append({'t':t,'junctionLength':len(J),'outer':a,'inner':k,'frames':cuts})
            if first_empty is not None:
                regained.append(t)
        raw=d.mw_next_j(t,J)
        # Preserve the existing source gauge for phases4..8; later use
        # exact maximal U/V extraction, allowing zero actual LEFT tiles.
        N=list(raw)
        u=0
        umax=1 if t<=8 else len(N)//len(d.U(t+1))
        while u<umax and N[:len(d.U(t+1))]==d.U(t+1):
            N=N[len(d.U(t+1)):]
            u+=1
        p=0
        pmax=[1,1,0,1,1][t-4] if t<=8 else len(N)//3
        while p<pmax and len(N)>=3 and N[-3:]==d.V(t+1):
            N=N[:-3]
            p+=1
        assert raw==d.U(t+1)*u+N+d.V(t+1)*p
        an=max(0,a+u-1)
        kn=max(0,k+p+d.pc(t)-2)
        nonpal,ordinary=check_step(t,J,N,a,an,k,kn)
        row={'t':t,'J':J,'outer':a,'inner':k,'leftTrim':u,'rightTrim':p,
             'nextOuter':an,'nextInner':kn,'nonpal':nonpal,'ordinaryStep':ordinary,
             'proofMargin':a>=2 and k>=2}
        if not nonpal or not ordinary:
            status='ORDINARY_EQUALITY_OR_NONPAL_FAILURE'
            break
        J,a,k=N,an,kn
    else:
        status='FINITE_LIMIT'
    return {'label':label,'originalP':P0,'initial':initial,
            'limits':{'lastPhase':limit,'initialNeutralParameter':neutral,
                      'initialInner':inner,'initialOuter':outer,'untrimMax':2},
            'status':status,'lastChecked':row,'firstNoCorrelatedFrame':first_empty,
            'regainedPhases':regained,'frameEvents':events,
            'checkedTrajectorySha256':digest.hexdigest()}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=160)
    parser.add_argument('--outer',type=int,default=4)
    parser.add_argument('--inner',type=int,default=40)
    parser.add_argument('--out',default=str(Path(__file__).with_suffix('.json')))
    args=parser.parse_args()
    cases=[('plain',d.U(0)+[16,4,7]),('extra_9_9',d.U(0)+[9,9,16,4,7])]
    results=[run(label,P,n,args.inner,args.outer,args.limit) for label,P in cases for n in [0,4,12,32]]
    payload={'status':'COMPUTATIONAL_EVIDENCE_ONLY','sourcePin':d.SOURCE_PIN,
             'scope':'Bounded actual-word recuts; no physical family closure or P196 verdict',
             'results':results}
    Path(args.out).write_text(json.dumps(payload,indent=2)+'\n')
    for r in results:
        print(json.dumps({'label':r['label'],'neutral':r['limits']['initialNeutralParameter'],
              'status':r['status'],'phase':r['lastChecked']['t'],
              'firstNoFrame':r['firstNoCorrelatedFrame'],'regainedPhases':r['regainedPhases'],
              'frameEvents':len(r['frameEvents'])}))
