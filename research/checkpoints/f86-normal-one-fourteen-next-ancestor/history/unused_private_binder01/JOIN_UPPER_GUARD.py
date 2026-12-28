import itertools,json,pathlib
B=pathlib.Path(__file__).resolve().parent
nextrows=json.loads((B/'EXPLORATORY_NEXT_ROWS.json').read_text())['ordinary_upper_wrap_necessary_rows']
guard=json.loads(pathlib.Path('/workspace/scratch/root64-frame-high-exit-next-0001/EXPLORATORY_ROWS.json').read_text())['rows']
accepted=[]
for row in nextrows:
 m=row['m'];z=row['row30'][3];qnext=row['row31'][3]
 for old in guard:
  if (old['m'],old['n'])!=(m,z):continue
  e=old['q_next_reflected'];k=old['B_next_reflected'];ell=old['C_next_reflected']
  lowQ=(z+1)//10;lowB=old['B_next']//10;lowC=(old['C_next']+old['C_current']//10)//10
  for f,g,h in itertools.product(range(2),repeat=3):
   if (qnext+f)//10!=e:continue
   b=(qnext+lowQ)%10+(z+e)%10
   if (b+g)//10!=k:continue
   c=(b+lowB)%10+(b+g)%10
   if (c+h)//10!=ell:continue
   d=(c+lowC)%10+(c+h)%10
   if d>9:continue
   accepted.append({'UTR':row,'QBC30':old,'next_reflected_QBC':[f,g,h],'row31_BCD':[b,c,d]})
out={'scope':'New necessary two-column guard join only, no full word or actual196 realization and no Lean claim. Uses saved predecessor projections without rerunning them.','input_upper_rows':len(nextrows),'rows':accepted}
(B/'EXPLORATORY_UPPER_GUARD_JOIN.json').write_text(json.dumps(out,indent=2)+'\n')
summary=sorted({(r['UTR']['m'],r['UTR']['row_index'],r['UTR']['row30'][0],r['UTR']['row30'][3],r['UTR']['row31'][0],r['UTR']['row31'][3]) for r in accepted})
print(json.dumps({'witness_count':len(accepted),'surviving_rows':summary,'old_row_count':len({(r['UTR']['m'],r['UTR']['row_index']) for r in accepted})}))
