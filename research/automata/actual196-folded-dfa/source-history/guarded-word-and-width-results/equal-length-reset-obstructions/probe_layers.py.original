"""Independent finite discovery audit. All claims in FORWARD.md use checked Lean terms."""
from image_search import ancestors,centers,encode,step
from make_ranges import pull

def parents(w):
    return sorted(set((tuple(q),z) for q,z in ancestors((list(w[0]),w[1]),True)),key=repr)

def prev(words):
    return sorted(set(u for w in words for u in parents(w)),key=repr)

if __name__=='__main__':
    for w in [((1,0,12),None),((1,0,16),16),((1,1,12),None),((1,1),6),((7,),18),((1,),None)]:
        print(w,'parents',parents(w),'grandparents',prev(parents(w)))
    x=5490200
    for _ in range(3):
        w=encode(x)
        print(x,w)
        x+=int(str(x)[::-1])
        assert encode(x)==step(w)[0]
    for p in ([1],[1,0],[1,1],[10,9],[1,0,12],[10,9,2]):
        print('open-prefix',p,pull(p))
    for b in [0,1]:
        for z in centers:
            depths=[]
            for x in range(19):
                frontier=[((1,b,x),z)]
                d=0
                while d<3:
                    frontier=prev(frontier)
                    if not frontier:break
                    d+=1
                depths.append(d)
            print('diagnostic-depth-capped-at-3, first two, center, results for x=0..18:',1,b,z,depths)
