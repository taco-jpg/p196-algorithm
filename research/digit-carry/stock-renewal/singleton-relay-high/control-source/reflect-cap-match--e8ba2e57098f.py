#!/usr/bin/env python3
"""Exact reflected-head cut matching; no whole-seed forward scan.

The 12 head rows are the fixed first 54 columns from MultiwallTimerData
blob 00298c7ccb28fc8f200d6d7bc48d21e7c1891b78. Only the center seam is evolved. The independently
periodic left wall and its old high stock are not simulated.

The reflection theorem explains why the unmodified cap fails at k=0.
The corrected seam check below is a finite, restricted negative result,
not an all-width impossibility theorem for modified caps.
"""
ROWS = [
  [
    ":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<999",
    1
  ],
  [
    "15:<=:37>;4239?79?;>==>55<6?67;<8449@82:?=<<;<A4547299",
    0
  ],
  [
    "2;16817?939479:@9;4:889;;4>:=?35A899<A51<86646?9:8>599",
    0
  ],
  [
    "523<@2?:97B8?91>03:0AA933:928;7;>B995?;34A<<8=;01B8<99",
    0
  ],
  [
    ":475=6;19@@B:9481702??977095A2@3:A99<;379?65B7313@B499",
    1
  ],
  [
    "15;<9:83;6>@:0><98728<5A>79>=:9:4980355:A5<;>@:44:@=>9",
    0
  ],
  [
    "2;3601A72>9>12959A>4A4<?9@9982019B@06:;1?<54:>1991>899",
    0
  ],
  [
    "527<03>?590934B;9?9:>:5<0=99A4039A=1=134;5;9193BB38B99",
    0
  ],
  [
    ":4?4179;;B0B69A40<02:1<42700?9079?7463692<293B7AA7A@99",
    1
  ],
  [
    "15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<@?@???69",
    0
  ],
  [
    "2;11;A>39300<=@49664648><B>0<;0@><74200<3;;366><><<;>9",
    0
  ],
  [
    "52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:66499",
    0
  ]
]

def build():
    data = []
    for raw, g in ROWS:
        q = [ord(x)-48 for x in raw] + [9]*11
        c = [0]
        for x in q:
            c.append((x+c[-1])//10)
        d = [0]*(len(q)+1)
        d[-1] = 1-c[-1]
        for i in range(len(q)-1,-1,-1):
            d[i] = (q[i]+d[i+1])//10
        assert d[0] == g
        data.append((q,c,d,g))
    def at(r,k):
        return 0 if k<0 else r[0][k]
    def lo(r,k):
        return 0 if k<0 else r[1][k]
    def hi(r,k):
        return 0 if k<0 else r[2][k]
    for t,r in enumerate(data):
        v=data[(t+1)%12]
        for k in range(-3,len(r[0])):
            x=(at(r,k)+lo(r,k))%10
            y=(at(r,k-1)+hi(r,k))%10 if r[3] else (at(r,k)+hi(r,k+1))%10
            assert x+y==at(v,k), (t,k,x+y,at(v,k))
    return data

DATA=build()

def reflected_step(t,k,z):
    """k: cut in unreversed head; z: actual center digit or None."""
    q,c,d,g=DATA[t%12]
    cv=lambda a: 0 if a<0 else c[a]
    dv=lambda a: 0 if a<0 else d[a]
    qv=lambda a: 0 if a<0 else q[a]
    lo,hi=dv(k),cv(k)
    if z is None:
        if lo!=hi:
            return None
        if not g:
            return k,None
        return k+1,(qv(k)+hi)%10
    if (2*z+lo)//10 != hi:
        return None
    m=(2*z+lo)%10
    if not g:
        return k,m
    if m!=(qv(k-1)+dv(k))%10:
        return None
    return k,None

def corrected_step(t,cap,z):
    """Only the true cap plus two padding 9 columns.

    Incoming low port = complement of the physical head stock's low port.
    The returned high port MUST be that head stock's low port.
    Two padding columns ensure exact left delay on a growth step.
    """
    h=DATA[t%12][1][-1]
    g=DATA[t%12][3]
    q=[9,9]+cap
    c=[1-h]
    for x in q:
        c.append((x+c[-1])//10)
    m=None if z is None else (2*z+c[-1])%10
    d=[0]*(len(q)+1)
    d[-1]=c[-1] if z is None else (2*z+c[-1])//10
    for i in range(len(q)-1,-1,-1):
        d[i]=(q[i]+d[i+1])//10
    if d[0]!=h:
        return None,(h,d[0])
    L=[(x+c[i])%10 for i,x in enumerate(q)]
    H=[(x+d[i+1])%10 for i,x in enumerate(q)]
    if g:
        a=[L[i]+(H[i-1] if i else (9+h)%10) for i in range(len(q))]
        zz=H[-1] if z is None else None
        if z is not None:
            a.append(H[-1]+m)
    else:
        a=[x+y for x,y in zip(L,H)]
        zz=m
    assert a[:2]==[9,9], (t,a[:2])
    i=0
    while i<len(a) and a[i]==9:
        i+=1
    return (a[i:],zz,i-2),None

def run():
    # Pure reflected cap cannot move beyond k=0 for any initial phase
    # or true parity while starting in a homogeneous terminal zero stock.
    for phase in range(12):
        for z0 in [None,0]:
            k,z,t=-2,z0,phase
            while True:
                ans=reflected_step(t,k,z)
                if ans is None:
                    assert k==0 and z is None and DATA[t%12][3]==1
                    break
                k,z=ans
                t+=1
            print("exact mirror stops",phase,z0,"at",t,"k",k)
    # The only three even growth-contact head phases.
    for phase,expected in [(0,122),(4,118),(8,114)]:
        cap=DATA[phase][0].copy()
        while cap[-1]==9:
            cap.pop()
        cap.reverse()
        z=None
        bal=0
        for j in range(expected+1):
            t=phase+j
            # All exact original/selector relay entries have phase 1,
            # even parity, and a singleton 4 cap, optionally preceded by
            # one selector and a nonempty nine stock. Test the normalized cap.
            if t%12==1 and z is None:
                hit=(cap==[4] or (
                    len(cap)>=3 and cap[0] in range(10,19)
                    and cap[-1]==4 and all(x==9 for x in cap[1:-1])))
                assert not hit,(phase,j,cap)
            ans,fail=corrected_step(t,cap,z)
            if ans is None:
                assert j==expected and fail==(0,1),(phase,j,fail)
                print("corrected contact stops",phase,"after",j,"clocks",
                      "required/actual high port",fail,"stock increment",bal)
                break
            cap,z,delta=ans
            bal+=delta
        else:
            raise AssertionError("expected port mismatch did not occur")

if __name__=="__main__":
    run()
