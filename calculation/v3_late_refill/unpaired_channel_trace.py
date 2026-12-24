#!/usr/bin/env python3
"""Finite exact continuation after the complementary representation fails.
Uses existing general word A q R transport, without inventing a dual cap.
Every accepted step is cross-checked against mwNextJ and decimal reverse-add.
"""
import argparse
import json
from pathlib import Path
import full_correlated_trace as d
SCRIPT_ROOT=Path(__file__).resolve().parent

def run(source, limit=100):
    old=source['rows'][-1]
    assert old['t']==18 and old['failure']=='NON_V_PORT_COMPLEMENT'
    A=old['prefix']+d.dual(old['cap'])
    R=list(old['cap'])
    q,k=old['neutral'],old['inner']
    rows=[]
    for t in range(18,limit+1):
        J=A+[9]*q+R
        e,h=d.low(t,A),d.high(t,R)
        row={'t':t,'left':A,'right':R,'neutral':q,'inner':k,'leftLow':e,'rightHigh':h}
        rows.append(row)
        if e+h!=1:
            row['failure']='ACTUAL_NEUTRAL_OPPOSITION'
            break
        data=d.cap(t,R)
        l,lout=d.norm(A,d.cu(t))
        rev,rout=d.norm(A[::-1],h)
        if t%2:
            lp=d.left_port(t,rout)
            row['leftPort']=lp
            if lp!=d.U(t+1):
                row['failure']='ACTUAL_ODD_LEFT_PORT'
                row['requiredLeftPort']=d.U(t+1)
                break
            nextA=d.add(l,rev[::-1])
            nextq=q
        else:
            if q<1:
                row['failure']='NEUTRAL_STOCK'
                break
            nextA=d.add(l+[9*(1-e)],[d.norm(d.U(t)[::-1],rout)[0][0]]+rev[::-1])
            nextq=q-1
        raw=d.U(t+1)+nextA+[9]*nextq+data['next']+data['port']
        row['fullRawEquation']=raw==d.mw_next_j(t,J)
        assert row['fullRawEquation']
        nextR=data['next']+data['port']
        p,jr,jl=0,0,0
        while len(nextR)>3 and nextR[-3:]==d.V(t+1):
            nextR=nextR[:-3]
            p+=1
        while nextR and nextR[0]==9:
            nextR=nextR[1:]
            jr+=1
        while nextA and nextA[-1]==9:
            nextA=nextA[:-1]
            jl+=1
        nextq+=jr+jl
        nextk=k+p+d.pc(t)-2
        Jnext=nextA+[9]*nextq+nextR
        row.update({'rightTrim':p,'leftNines':jl,'rightNines':jr,'nextNeutral':nextq,'nextInner':nextk,
                    'rightPort':data['port'],'fullRecut':raw==d.U(t+1)+Jnext+d.V(t+1)*p})
        assert row['fullRecut']
        if min(k,nextk)<2:
            row['failure']='INNER_BAND_STOCK'
            break
        row.update(d.ordinary_check(t,J,Jnext,2,k,nextk))
        assert row['nonpal'] and row['ordinaryStep']
        A,R,q,k=nextA,nextR,nextq,nextk
    return {'label':source['label'],'status':rows[-1].get('failure','FINITE_LIMIT'),'rows':rows}

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--input',default=str(SCRIPT_ROOT / 'full_correlated_trace.json'))
    parser.add_argument('--out',default=str(SCRIPT_ROOT / 'unpaired_channel_trace.json'))
    args=parser.parse_args()
    initial=json.loads(Path(args.input).read_text())
    results=[run(source) for source in initial['results'][:2]]
    payload={'status':'COMPUTATIONAL_EVIDENCE_ONLY','scope':'General neutral word A q R after phase18; no all-time claim','sourcePin':d.SOURCE_PIN,'results':results}
    Path(args.out).write_text(json.dumps(payload,indent=2)+'\n')
    for result in results:
        row=result['rows'][-1]
        print(json.dumps({'label':result['label'],'status':result['status'],'t':row['t'],
                          'leftLow':row['leftLow'],'rightHigh':row['rightHigh'],
                          'leftSuffix':row['left'][-12:],'right':row['right'],
                          'neutral':row['neutral'],'inner':row['inner']}))
