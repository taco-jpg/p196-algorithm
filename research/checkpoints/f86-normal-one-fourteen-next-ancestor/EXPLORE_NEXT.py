import itertools,json,pathlib
B=pathlib.Path(__file__).resolve().parent
parent=pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-filtered-0001/RECORDED_SCALAR_ROWS.json')
rows=json.loads(parent.read_text())['rows'];result=[];upper=[];lower=[]
for m,records in rows.items():
 for index,row in enumerate(records):
  u,t,r,z,a,b,c=row;p=u-4
  lows=((u+1)//10,t//10,(r+1)//10)
  for n,x,y,w in itertools.product(range(19),range(2),range(2),range(2)):
   v=(n+lows[0])%10+(n+x)%10
   s=(v+lows[1])%10+(v+y)%10
   q=(s+lows[2])%10+(s+w)%10
   if ((n+x)//10,(v+y)//10,(s+w)//10)!=(a,b,c):continue
   record={'m':int(m),'row_index':index,'row30':row,'ordinary_P30':p,'low31':list(lows),'row31':[n,v,s,q,x,y,w]}
   result.append(record)
   if n==2*p+1:upper.append(record)
   if p>0 and n==2*p-1:lower.append(record)
out={'scope':'New row31 necessary scalar exploration after the already checked47 rows. No whole-array realization or checked theorem is asserted by this script.','old_rows':sum(map(len,rows.values())),'all_necessary_rows':result,'ordinary_upper_wrap_necessary_rows':upper,'ordinary_lower_wrap_necessary_rows':lower}
(B/'EXPLORATORY_NEXT_ROWS.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'all_rows':len(result),'upper_rows':len(upper),'lower_rows':len(lower),'upper_old_rows':sorted({(x['m'],x['row_index']) for x in upper}),'lower_old_rows':sorted({(x['m'],x['row_index']) for x in lower}),'upper_q29_u30':sorted({(x['m'],x['row30'][0]) for x in upper})}))
