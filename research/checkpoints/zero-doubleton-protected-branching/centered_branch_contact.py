#!/usr/bin/env python3
"""One intrinsic true-centered contact u=4. Initial odd q=[16,16]0^4[4,4],c0.
First GFGFGFF exact safe branching with terminal-centered protector, then one
contact macro and stop at first head waveform deviation. No u/horizon scan.
Usage python3 centered_branch_contact.py parity_alias.py (provider283dbe...).
"""
import sys,json,importlib.util
sp=importlib.util.spec_from_file_location('p',sys.argv[1]);M=importlib.util.module_from_spec(sp);sp.loader.exec_module(M);phys=M.phys
clock=(1,0,1,0,1,0,0);head=(16,7,15,6,13,4,8,16)
def raw(n):
    s=str(n);return tuple(int(s[i])+int(s[-1-i]) for i in range(len(s)//2)),None if len(s)%2==0 else 2*int(s[len(s)//2])
def main():
    q=(16,16,0,0,0,0,4,4);c=0
    hi=[min(9,x) for x in q];lo=[x-y for x,y in zip(q,hi)]
    n=int(''.join(map(str,hi+[c//2]+lo[::-1])));seed=n;log=[]
    for t in range(19):
        assert raw(n)==(q,c)
        if str(n)==str(n)[::-1]:
            print(json.dumps({'status':'actual palindrome','age':t,'seed':str(seed),'palindrome':str(n),'log':log}));return
        if t==7:assert (q,c)==((16,16,0,16,16,1,14,2,3,14),None),'intrinsic gap0 contact'
        if t==14:assert (q,c)==((16,16,5,9,10,6,15,7,8,13,9),2),'first actual contact macro'
        # Exact candidate role-return to original source shape with bigger gap.
        if t and c==0 and q[:2]==(16,16) and q[-2:]==(4,4) and all(x==0 for x in q[2:-2]):
            print(json.dumps({'status':'actual same-family reentry; not all-width recurrence yet','age':t,'gap':len(q)-4,'q':q,'c':c,'log':log}));return
        if q[0]!=head[t%7]:
            print(json.dumps({'status':'first actual head waveform deviation after contact','age':t,'expected_head':head[t%7],'actual_head':q[0],'q':q,'c':c,'seed':str(seed),'log':log}));return
        Y,C,g,_=phys(q,c);assert g==clock[t%7],(t,'clock deviation',g)
        log.append({'t':t,'q':q,'c':c,'g':g})
        q,c=Y,C;n+=int(str(n)[::-1])
    print(json.dumps({'status':'fixed intrinsic contact stop','q':q,'c':c,'log':log}))
if __name__=='__main__':main()
