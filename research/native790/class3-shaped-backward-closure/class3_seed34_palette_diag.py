exec(open('backward_column_diag.py').read().split('\nfor x in (6,12):')[0])
D=[[(0,6,1),(1,17,1),(1,18,1)],[(1,12,2),(1,13,2),(1,15,2),(1,16,2)],[(0,6,1),(0,8,1),(1,11,1),(1,13,1)],[(0,2,2),(0,7,2),(1,12,2),(1,17,2)],[(0,6,3),(1,15,3)],[(0,3,3),(1,12,3)],[(0,6,3),(1,15,3)],[(0,0,2),(0,1,2),(1,12,2)],[(0,2,1),(0,3,1),(0,5,1),(0,6,1)],[(0,5,2),(0,7,2),(1,10,2),(1,12,2)],[(0,1,1),(0,6,1),(1,11,1),(1,16,1)],[(0,3,3),(1,12,3)],[(0,6,3),(1,15,3)],[(0,3,3),(1,12,3)]]
def arc(j,p,q):
 t,s=p;u,v=q;return ok(w[j],t,u[1]) and ok(w[j],s,v[1]) and advance(w[j],s,t[1],u[1])==t
P=[{(t,s) for t in D[j] for u in D[(j+1)%14] if ok(w[j],t,u[1]) for s in S if advance(w[j],s,t[1],u[1])==t and any(ok(w[j],s,v) for v in range(19))} for j in range(14)]
print('firstOut',list(map(len,P)))
tables=[P]
for k in range(30):
 Q=[{a for a in P[j] if any(arc((j-1)%14,b,a) for b in P[(j-1)%14]) and any(arc(j,a,b) for b in P[(j+1)%14])} for j in range(14)]
 print(k+1,[len(z) for z in Q],'bad',[len([a for a in z if a[1] not in D[j]]) for j,z in enumerate(Q)])
 tables.append(Q)
 if all(all(p[1] in D[j] for p in Q[j]) for j in range(14)):break
 P=Q
