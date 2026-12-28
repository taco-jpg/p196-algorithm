import itertools,json,pathlib
r=pathlib.Path(__file__).resolve().parent
out=r/'NEW_FUTURE_PORTS.json'
assert not out.exists()
ports=[];future=[]
for q30,us,th31,rh31,rl31 in [(18,[3,4,9],0,1,0),(9,[4,5,6,9],1,0,1)]:
 for u,a,b,c in itertools.product(us,range(2),range(2),range(2)):
  t=(u+1)%10+(u+a)%10;r31=t%10+(t+b)%10;q=r31%10+(r31+c)%10 if rl31==0 else (r31+1)%10+(r31+c)%10
  if (u+a)//10!=0 or (t+b)//10!=th31 or (r31+c)//10!=rh31:continue
  row={'q30':q30,'u31':u,'t31':t,'r31':r31,'q31':q,'backU32':a,'backT32':b,'backR32':c}
  ports.append(row)
  for qh32,bh32,ch32 in itertools.product(range(2),repeat=3):
   qh31=(q+qh32)//10;qh30=(q30+qh31)//10
   B30=(q30+1)%10+(16+qh30)%10
   B31=(q+1)%10+(q30+qh31)%10
   bl31=B30//10;bh31=(B31+bh32)//10
   C30=B30%10+(B30+bh31)%10
   C31=(B31+bl31)%10+(B31+bh32)%10
   cl31=(C30+1)//10;ch31=(C31+ch32)//10
   D30=(C30+1)%10+(C30+ch31)%10
   D31=(C31+cl31)%10+(C31+ch32)%10
   if D30<=9 and D31<=9:
    future.append(dict(row,backQ32=qh32,backB32=bh32,backC32=ch32,backQ31=qh31,B30=B30,B31=B31,lowB31=bl31,C30=C30,C31=C31,lowC31=cl31,D30=D30,D31=D31))
def classes(rows):
 return {str(q):{'u31':sorted({x['u31'] for x in rows if x['q30']==q}),'q31':sorted({x['q31'] for x in rows if x['q30']==q}),'pairs':sorted({(x['u31'],x['q31']) for x in rows if x['q30']==q})} for q in [18,9]}
report={'schema':1,'status':'NEW_FINITE_EXPLORATION_NOT_LEAN_ACCEPTANCE','source_parent':'366a333c9a8dfec8e3758ccd39ec591064d694cf','reuse':'The current checked U31 support is used; no prior finite or Lean suite is rerun.','triple_ports':ports,'triple_count':len(ports),'future_ports':future,'future_count':len(future),'before_future':classes(ports),'after_future':classes(future),'lowQ30':1,'lowQ31':1,'Frame28':{'q28':9,'lowQ28':0,'B28':9,'lowB28':1,'lowC28':0},'q29':16,'actual_history_constraints_only':True,'new_public_premises':0}
out.write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['triple_count','future_count','before_future','after_future']},indent=2))
