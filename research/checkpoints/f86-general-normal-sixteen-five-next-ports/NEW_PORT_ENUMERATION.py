from pathlib import Path
import itertools,json,hashlib
B=Path(__file__).resolve().parent
out=B/'NEW_PORT_ENUMERATION.json'
assert not out.exists()
rows=[];future=[];inputs=0
for q,beta,e,f in itertools.product(range(19),range(2),range(2),range(2)):
 alpha=(q+beta)//10
 b36=14+alpha
 b37=q%10+(9+alpha)%10
 bh37=(b37+e)//10
 c36=(b36+1)%10+(b36+bh37)%10
 cl37=c36//10
 c37=(b37+1)%10+(b37+e)%10
 ch37=(c37+f)//10
 d36=c36%10+(c36+ch37)%10
 d37=(c37+cl37)%10+(c37+f)%10
 inputs+=1
 if (b36+bh37)//10==1 and (c36+ch37)//10==1 and d36<=9 and d37<=9:
  future.append(dict(q37=q,qh38=beta,bh38=e,ch38=f,qh37=alpha,B36=b36,B37=b37,bh37=bh37,C36=c36,cl37=cl37,C37=c37,ch37=ch37,D36=d36,D37=d37))
triple_inputs=0
for u,a,b,c in itertools.product(range(19),range(2),range(2),range(2)):
 triple_inputs+=1
 t=(u+1)%10+(u+a)%10
 r=(t+1)%10+(t+b)%10
 q=(r+1)%10+(r+c)%10
 if (u+a)//10==0 and (t+b)//10==0 and (r+c)//10==0:
  matches=[i for i,x in enumerate(future) if x['q37']==q]
  if matches:rows.append(dict(U37=u,T37=t,R37=r,Q37=q,back_UTR38=[a,b,c],future_port_indices=matches))
report=dict(schema=1,status='NEW_BOUNDED_ARITHMETIC_DATA_ONLY',source_parent_commit='0f92c0924e10fea3c6a455529502c3a460f435f2',source_parent_readback='b0e3e74f8546c1ec53bf1227be8fc2aa8d7aca70',current_history='Q34=18,Q35=5; checked row36=18/17/14/9; lowUTR37=111,reflectedUTR37=000; B36=14+backQ36,lowB36=1,lowC36=0,reflectedB/C36=11',future_input_ports=inputs,triple_input_ports=triple_inputs,future_ports=future,triple_rows=rows,Q37_support=sorted({x['q37'] for x in future}),actual_Q37_support=sorted({x['Q37'] for x in rows}),actual_U37_support=sorted({x['U37'] for x in rows}),enumeration_executions=1,prior_enumerations_repeated=0,Lean_calls=0,realizability_claimed=False)
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k not in ['future_ports','triple_rows']}))
print(json.dumps(rows))
