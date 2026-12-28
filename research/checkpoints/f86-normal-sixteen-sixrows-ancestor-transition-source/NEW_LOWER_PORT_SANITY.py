import pathlib,json,itertools
base=pathlib.Path(__file__).resolve().parent
rows=[(11,2,5,11,0,0,0),(11,2,6,14,0,1,1),(11,3,7,15,1,0,0),(12,4,9,9,0,0,0),(14,9,9,9,1,0,0)]
records=[]
for row in rows:
 u,t,r,q,a,b,c=row
 for x,y,z in itertools.product((0,1),repeat=3):
  u1=(u-10)+(u-10)
  t1=(u1+u//10)%10+(u1+x)%10
  r1=(t1+(t+1)//10)%10+(t1+y)%10
  actual=((u1+x)//10,(t1+y)//10,(r1+z)//10)
  records.append({'row':list(row),'next_reflected_bits':[x,y,z],'forced_next_UTR':[u1,t1,r1],'required_incoming_reflected':[a,b,c],'computed_incoming_reflected':list(actual),'compatible':actual==(a,b,c)})
assert len(records)==40 and not any(x['compatible'] for x in records)
report={'schema':1,'status':'PASS_NEW_CLOSED_LOWER_PORT_SANITY_DATA_ONLY','ports':40,'compatible':0,'records':records,'source_scope':'Only the newly proposed next-lower-mismatch consequence. This does not rerun the prior 30000-state search or any prior scalar suite.','source_theorem':'six_lower_double_impossible','native_executions':0,'old_state_exploration_rerun':False,'old_scalar_suites_rerun':False,'realizability_claim':False,'full_state_closure_claim':False}
with (base/'NEW_LOWER_PORT_SANITY_REPORT.json').open('x') as f:f.write(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'ports':40,'compatible':0}))
