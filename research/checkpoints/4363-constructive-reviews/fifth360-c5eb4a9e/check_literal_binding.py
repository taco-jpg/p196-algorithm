import pathlib,json,hashlib
P=pathlib.Path('/workspace/scratch/4363bdac4ce9/route_fifth_increment')
I=P/'inputs'
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
pins={'emit_fifth_increment.py':'ba0441dfcb541f9995acd6c3373dc9595d5afc6834a856bdea96089947e9067f','fifth-increment-extra.cnf':'5f89c2758437d6eb4236240525038c72d2c9a2eaabfbc302f231d03508faf913','fifth-increment-supplement.json':'43a48fe1596470dff2c5a66448c97a106f574f2b0ece35b3bfe699d9176f65e9'}
for n,h in pins.items():assert H(P/n)==h,n
for n,h in [('cdcl-model.json','f0b0fc47bd175e05bc77130be7a16a37589130ca5060347cedc95d822cb14d58'),('sat-mapping.json','68c2c1278088348384fbc7d7b73866cedd1c7e41d0540dbb69a0ab3c6860884b'),('cdcl_encoding.py','7c44158a4f3a10f1102f7820fee5d142f0cbc380acb78f76efa231cc81132488')]:assert H(I/n)==h,n
r=json.loads((P/'fifth-increment-supplement.json').read_text())
model=json.loads((I/'cdcl-model.json').read_text());mapping=json.loads((I/'sat-mapping.json').read_text())
for n,h in [('BOUND_PLAN.json','ad6d43451ac1183308ad870aa5c6ff0b614be1d05e4a1219296528741ecff2b7'),('FIFTH_EXPORT_BINDING.json','faed1f5c0307b65ceae2dbc28f20f1580dd7082fe5f65a573b73cb96c9933eaa'),('plan-input.json','b342d2b8bbc2c44a77a3144f44a19764f519aa1803d26d0c2376c123d53bfde2'),('fifth-export.txt','7a0b8907cd8a9d1fcb198c192c91daa268d4e162339479ec8f83e1a0358a3e55')]:assert H(I/n)==h,n
plan=json.loads((I/'BOUND_PLAN.json').read_text())
raw=(P/'fifth-increment-extra.cnf').read_bytes()
lines=raw.splitlines()
assert [a for a in lines if a.startswith(b'p')]==[b'p cnf 306606 360']
clauses=[list(map(int,a.split()))[:-1] for a in lines if a and not a.startswith((b'c',b'p'))]
assert len(clauses)==len(r['bindings'])==360
expected=[]
for t,ids in enumerate(model['X']):
 p=plan['phases'][t%12]
 for j,values in enumerate(p['newUnary']):
  for v in values:expected.append(('coefficient',t,[(ids[18+j],v)]))
 for c in p['newPairs']:expected.append(('pair',t,[(ids[20],c%19),(ids[21],c//19)]))
 for c in p['newPairsImpliedByUnary']:
  assert c%19 in p['newUnary'][2] or c//19 in p['newUnary'][3]
assert len(expected)==360
for index,((kind,t,prefix),b,c) in enumerate(zip(expected,r['bindings'],clauses)):
 assert b['kind']==kind and b['row']==t and b['phase']==t%12
 assert b['prefix']==[[v,a] for v,a in prefix]
 lits=[]
 for v,a in prefix:
  assert model['dom'][v]>>a&1
  bits=mapping['bits'][v]
  assert a<(1<<len(bits))
  lits.extend(-bit if a>>j&1 else bit for j,bit in enumerate(bits))
 ls=set(lits);assert 1 not in ls
 ls.discard(-1)
 assert ls and not any(-v in ls for v in ls)
 assert sorted(ls)==sorted(c)
 assert c==b['clause']
 if kind=='coefficient':
  v,a=prefix[0]
  assert b['variable']==v and b['value']==a and b['bits']==mapping['bits'][v]
  assert model['X'][t][b['column']]==v
 else:
  assert b['columns']==[20,21] and b['variables']==[v for v,a in prefix]
  assert b['code']==19*prefix[1][1]+prefix[0][1]
  assert b['bits']==[mapping['bits'][v] for v,a in prefix]
fourth=pathlib.Path('/workspace/scratch/4363bdac4ce9/route_fourth_unary/fourth-unary-pairs-extra.cnf')
assert H(fourth)=='79dae1c8c995cccbfb1a27b18471dc7f25268f27d9575816037560d0550891ef'
def body(b):return b''.join(a for a in b.splitlines(keepends=True) if a.strip() and not a.startswith((b'c',b'p')))
old,new=body(fourth.read_bytes()),body(raw)
assert len(old)==r['existing_fourth_body_bytes'] and hashlib.sha256(old).hexdigest()==r['existing_fourth_body_sha256']
assert len(old+new)==r['combined_body_bytes'] and hashlib.sha256(old+new).hexdigest()==r['combined_body_sha256']
assert [sum(1 for b in r['bindings'] if b['kind']=='coefficient' and b['column']==c) for c in range(18,22)]==[60,100,80,0]
out={'status':'PASS_INDEPENDENT_SOURCE_AND_360_LITERAL_BINDING','source_commit':'c5eb4a9eadf43c89c3b5fb473303cf94f0878329','pins':pins,'clauses_checked':360,'actual_rows':240,'coordinate_order':[18,19,20,21],'pair_order':[20,21],'pair_code':'19*x+z','coefficient_counts':[60,100,80,0],'pair_clauses':120,'omitted_pair_premises_checked':80,'original_domain_guards_checked':True,'old_fourth_body_bytes_unchanged':len(old),'combined_body_sha256':hashlib.sha256(old+new).hexdigest(),'recorded_controls':r['controls'],'control_reruns':0,'solver_calls':0,'propagation_calls':0,'compiler_calls':0,'production_changes':0,'scope':'Inactive append only; retain Fourth1240 and bind any later epoch to the exact accepted source/export.'}
print(json.dumps(out))
