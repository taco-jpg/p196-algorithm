#!/usr/bin/env python3
"""Exact coefficient certificate for an unbounded chronological meeting.
Each tuple (A,P,B,Q,C) denotes the decimal word A P^k B Q^k C, k>=0.
This is NOT an all-time recurrence or a Lean verification.
"""
from dataclasses import dataclass

BASE = 10**4
D = BASE - 1

@dataclass(frozen=True)
class Word:
    a: str
    p: str
    b: str
    q: str
    c: str

    def __post_init__(self):
        assert len(self.p) == len(self.q) == 4
        assert all(not x or x.isdecimal() for x in (self.a,self.p,self.b,self.q,self.c))

    def digits(self,k):
        assert k>=0
        return self.a+self.p*k+self.b+self.q*k+self.c

    def reversed(self):
        return Word(self.c[::-1],self.q[::-1],self.b[::-1],self.p[::-1],self.a[::-1])

    def coefficients(self):
        """Ascending coefficients of (BASE-1)*value in T=BASE^k."""
        a,p,b,q,c=(int(s or '0') for s in (self.a,self.p,self.b,self.q,self.c))
        w=10**(len(self.b)+len(self.c)); v=10**len(self.c)
        return (D*c-q*v, D*b*v+q*v-p*w, D*a*w+p*w)

    def canonical(self):
        return self.digits(0)[0]!='0' and self.digits(1)[0]!='0'

    def width0(self):
        return len(self.a)+len(self.b)+len(self.c)

    def safe(self):
        """Sufficient sign certificate for N(T)-reverse(N(T)), T>=1."""
        a,b,c=sub(self.coefficients(),self.reversed().coefficients())
        # Express in U=T-1>=0.
        cs=(a+b+c,b+2*c,c)
        return (cs[0]>0 and min(cs)>=0) or (cs[0]<0 and max(cs)<=0)

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def step(a,b):
    assert a.canonical() and b.canonical()
    assert add(a.coefficients(),a.reversed().coefficients())==b.coefficients()
    assert b.width0()-a.width0() in (0,1)
    return 'G' if b.width0()>a.width0() else 'F'

X=[
 Word('','1221','1221977887780221','1221',''),
 Word('','2442','2442855775571442','2442',''),
 Word('','4884','4884611551153884','4884',''),
 Word('','9768','9768123102318768','9768',''),
 Word('1','8448','844625511553744','8844','7'),
 Word('9','2937','29198062708019','3729','28'),
]
Y=[
 Word('1','2112','211088877889111','2211','1'),
 Word('2','3234','323077656769223','4323','2'),
 Word('4','6468','646045313539546','8646','4'),
 X[-1],
]
PX=[Word('','9990','999977790000222','0222',''),
    Word('','1221','1220999987790000','0000','')]
PY=[Word('','9999','9999888700001112','2112',''),
    Word('1','1912','1909979880900200','0200','')]

def check():
    for label,S in [('X',X),('Y',Y)]:
        w=''.join(step(a,b) for a,b in zip(S,S[1:]));assert w==('FFFGF' if label=='X' else 'FFF')
        for i,a in enumerate(S):
            assert a.safe(),(label,i,a,sub(a.coefficients(),a.reversed().coefficients()))
        print(label,'clock',w,'base widths',[a.width0() for a in S])
    assert X[-1]==Y[-1]
    for label,P,S in [('X',PX,X),('Y',PY,Y)]:
        assert ''.join(step(a,S[0]) for a in P)=='GF'
        for a in P:
            assert a.safe()
        print(label,'alias parent base widths',[a.width0() for a in P])
    print('PASS: all repetition counts, exact coefficient identities and nonpalindrome signs')
    print('No all-time closure; not an existence proof.')
if __name__=='__main__':check()
