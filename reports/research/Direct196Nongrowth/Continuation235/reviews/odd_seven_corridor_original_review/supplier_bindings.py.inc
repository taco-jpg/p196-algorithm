 root=j(r.authorities['root226']);parent=j(r.authorities['parent_original_review'])
 r.ok('Genuine Root226 and parent original review',r.authorities['root226']['git_blob']=='e9a9d66836f7d970f5064eed4205e2686820dbf9' and root['status']=='ACCEPTED_TWO_COMPLETE_MODULES' and root['before']==224 and root['after']==226 and r.authorities['parent_original_review']['git_blob']=='551ea6974fac766bd4decbb2b2ecc23ba6ff03f5' and parent['check_count']==172 and parent['finding_count']==15)
 pn='P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight';matches=[v for v in root['modules'] if v['module']==pn];r.ok('Unique admitted OddSevenEight',len(matches)==1);pr=matches[0];accepted={}
 r.ok('Exact admitted OddSevenEight parent source/object',pr['source']==parent['source']==core(f['work/'+pn.replace('.','/')+'.lean']) and pr['object']==parent['object']==core(f['work/'+pn.replace('.','/')+'.olean']) and pr['independent_original_review']==core(r.authorities['parent_original_review']))
 parentpins=parent['all_original_pins']
 for n in olds:
  path='work/'+n.replace('.','/')
  if path+'.lean' in parentpins:
   r.ok('Inherited admitted parent supplier '+n,core(f[path+'.lean'])==parentpins[path+'.lean'] and core(f[path+'.olean'])==parentpins[path+'.olean'])
   accepted[n]={'module':n,'source':core(f[path+'.lean']),'object':core(f[path+'.olean']),'authority':core(r.authorities['parent_original_review']),'root_admission':core(r.authorities['root226'])}
 r.ok('Same admitted Foundation trace',core(f['work/P196/Foundations/LychrelDigitSums.trace'])==parentpins['work/P196/Foundations/LychrelDigitSums.trace'])
 recordtext=b(r.authorities['supplier_records']);r.ok('Earlier accepted descriptor context unchanged',recordtext==packet['files']['context/ACCEPTED_SUPPLIER_RECORDS.json']['content']);records=j(r.authorities['supplier_records'])['accepted']
 for v in records.values():
  n=v['module'];z=v.get('accepted_import',v);path='work/'+n.replace('.','/');admit=v.get('acceptance_blob',v.get('root_acceptance'));binding=next(q for q in rv['supplier_bindings'] if q['module']==n)
  r.ok('Accepted exact original source/object '+n,v['status'].startswith('ACCEPTED_ORIGINAL_') and core(z['source'])==core(f[path+'.lean'])==binding['source'] and core(z['object'])==core(f[path+'.olean']) and admit==binding['admission'])
  accepted[n]={'module':n,'source':core(z['source']),'object':core(z['object']),'admission':admit,'record_context':core(r.authorities['supplier_records'])}
 r.ok('Every old semantic source/object has an existing admission',set(accepted)==set(olds))
 suppliers=list(accepted.values())
