"""Exploratory exact folded-carry product; NOT a Lean certificate.

Uses original Agent107 arithmetic with source coefficients 0..18 and actual
new high carries 0/1. Same emitted coefficients pass to the next stage.
Terminal processing retains optional centres and odd-overflow extra pairs.
Final word is globally binary {0,11}; its first half starts B_m, m>=4.
Run: python3 global_binary_product.py --clock 1,1,0,0,0 --limit 100000
"""
import argparse, json

def next_g(g,y):
    if y not in (0,11):return None
    if g<2:return g+1 if y==11 else None
    if g<6:return g+1 if y==0 else None
    if g==6:return 6 if y==0 else 7
    if g==7:return 8 if y==11 else None
    return 8

def step(s,a):
    lo,hi,de,ov=s
    for newhi in (0,1):
        if a>18 or (a+newhi)//10!=hi:continue
        y=(a+lo)%10+(de if ov else (a+newhi)%10)
        t=((a+lo)//10,newhi,(a+newhi)%10 if ov else 0,ov)
        yield y,t

def edges(states):
    for a in range(19):
        fr=[(a,(),())]
        for s in states:
            fr=[(out,ns+(t,),ys+(v,)) for v,ns,ys in fr for out,t in step(s,v)]
        for y,ns,ys in fr:
            if y in (0,11):yield y,ns,a,ys

def finish_layer(s,tail,centre):
    if tail:
        for y,t in step(s,tail[0]):
            for ys,z in finish_layer(t,tail[1:],centre):yield (y,)+ys,z
        return
    lo,hi,de,ov=s
    if centre is None:
        if lo==hi:yield (),2*de if ov else None
    else:
        if not (0<=centre<=18 and centre%2==0 and (centre+lo)//10==hi):return
        d=(centre+lo)%10
        if ov:yield (d+de,),None
        else:yield (),2*d

def terminals(states,g,parity):
    for initial_center in ((None,) if parity==0 else tuple(range(0,19,2))):
        fr=[((),initial_center,())]
        for s in states:
            fr=[(tail,z,hist+((tail,z),)) for xs,c,hist in fr for tail,z in finish_layer(s,xs,c)]
        for tail,z,hist in fr:
            gg=g
            for y in tail:
                if gg is not None:gg=next_g(gg,y)
            if gg==8 and (z is None or z==0):yield initial_center,hist

def run(clock,limit):
    ini=tuple((0,g,g if g else 0,g) for g in clock)
    start=(ini,0);queue=[start];parent={start:None};cache={};found={};edge_count=0
    for idx,(states,g) in enumerate(queue):
        if len(queue)>limit:return dict(status='limit',clock=clock,reached=len(queue),processed=idx,limit=limit)
        for parity in (0,1):
            ts=list(terminals(states,g,parity))
            if ts and parity not in found:
                chain=[];key=(states,g)
                while parent[key] is not None:
                    prev,a,y,ys=parent[key];chain.append(dict(a=a,y=y,rows=ys));key=prev
                chain.reverse()
                found[parity]=dict(source_parity=parity,columns=chain,initial_center=ts[0][0],centres=ts[0][1],terminal_state=states)
        es=cache.get(states)
        if es is None:es=list(edges(states));cache[states]=es
        for y,ns,a,ys in es:
            if g==0 and a==0:continue
            gg=next_g(g,y)
            if gg is None:continue
            edge_count+=1;nxt=(ns,gg)
            if nxt not in parent:parent[nxt]=((states,g),a,y,ys);queue.append(nxt)
    return dict(status='exhausted',clock=clock,states=len(queue),port_states=len(cache),edges=edge_count,witnesses=found)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--clock',required=True);ap.add_argument('--limit',type=int,default=100000);ap.add_argument('--output')
    args=ap.parse_args();out=run(tuple(map(int,args.clock.split(','))),args.limit);text=json.dumps(out,indent=2)
    if args.output:open(args.output,'w').write(text+'\n')
    print(text)
