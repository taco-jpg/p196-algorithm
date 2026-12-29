exec(open('split-terminal.py').read().split('for label,obs')[0])
for label,obs in [('last=7',lambda b,q:1 if q==7 else 2),('last exact',lambda b,q:q+1),('head=7,last=7',lambda b,q:((1 if q==7 else 2) if b//3==0 else b//3)*3+(1 if q==7 else 2)),('last=7,length-mod2',lambda b,q:(1 if q==7 else 2)*2+(1-b%2)),('head=7,last=7,length-mod2',lambda b,q:((1 if q==7 else 2) if b//6==0 else b//6)*6+(1 if q==7 else 2)*2+(1-b%2))]:
 z=augment(t,f,obs)
 if z is None: print(label,'unknown cap');continue
 print(label,prune(*z),flush=True)
