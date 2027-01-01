"""Exact comparison of two independent folded stocks with one global periodic stock."""
from regular_image import *
if __name__=='__main__':
    p=Path(sys.argv[1] if len(sys.argv)>1 else '.')
    L0=DFA.read(p/'L0.bin');L1=DFA.read(p/'L1.bin')
    A=[88,11,11,88];B=[96,69,21,12]
    d=multi_regex([([0,89]+A*3,False),(A,True),([69,21,12]+B,False),(B,True),([96,69,21],False)],0)
    q,_=periodic_ordinary('99','1269','12680',10)
    assert d.subset(L0)[0] and q.subset(L0)[0]
    print('first multi sample',unfold(d.sample()),'first single sample',unfold(q.sample()))
    for t in range(21):
        a=d.subset(q)[0];b=q.subset(d)[0];g=d.subset(L1);h=q.subset(L1)
        print(t,'states',len(d.a),len(q.a),'multi<=single',a,'single<=multi',b,'multi safe',g[0],'single safe',h[0],flush=True)
        if a and b:print('EXACT LANGUAGE COALESCENCE AT',t,flush=True);break
        if not(g[0] and h[0]):print('failure',unfold(g[1]) if g[1] else None,unfold(h[1]) if h[1] else None);break
        d=image(d,L0);q=image(q,L0)
