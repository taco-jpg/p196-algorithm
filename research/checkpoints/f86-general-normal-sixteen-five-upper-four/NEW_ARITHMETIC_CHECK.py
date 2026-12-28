from pathlib import Path
import itertools,json
B=Path(__file__).resolve().parent
assert not (B/'NEW_ARITHMETIC_CHECK.json').exists()
future=[]
for q,beta,e,f in itertools.product(range(19),range(2),range(2),range(2)):
 y=q%10;b=(y+e)//10;z=(9+b)%10;w=(y+1)%10+(y+e)%10
 if (q+beta)//10!=1 or (w+(z+1)//10)%10+(w+f)%10>9:continue
 assert q in [9,10,11,14,15,16]
 if q==9:assert y==9 and (z+1)//10==1-e
 future.append(dict(q=q,beta=beta,e=e,f=f,Bnext=y,Ccurrent=z,Cnext=w,lowCnext=(z+1)//10))
triple=[]
for u,a,b,c in itertools.product(range(4,10),range(2),range(2),range(2)):
 t=u%10+(u+a)%10;r=(t+1)%10+(t+b)%10;q=(r+1)%10+(r+c)%10
 if (u+a)//10 or (t+b)//10 or (r+c)//10:continue
 assert (u,t,r,q,a,b,c)==(4,9,9,9,1,0,0)
 triple.append(dict(u=u,t=t,r=r,q=q,a=a,b=b,c=c))
report=dict(schema=1,status='PASS_NEW_BOUNDED_ARITHMETIC_ONLY',future_input_ports=152,triple_input_ports=48,future_survivors=future,triple_survivors=triple,enumeration_executions=1,historical_enumerations_repeated=0,Lean_calls=0,realizability_claimed=False)
(B/'NEW_ARITHMETIC_CHECK.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(dict(status=report['status'],future_survivors=len(future),triple_survivors=len(triple))))
