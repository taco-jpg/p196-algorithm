import pathlib,json,hashlib,difflib,re
root=pathlib.Path("/workspace/scratch/ffba608bf883/provenance/completion28_transport1_tail_repairs")
expected=[{"path":"RootEightPhaseThirtyFiveHeads/original/RootEightPhaseThirtyFiveHeads.lean","sha256":"054612b9fc7a555e2e7d235d2252ca6000ef7c78d535fd680ce8cb47a8ead6c0"},{"path":"RootEightPhaseThirtyFiveHeads/original/receipt.json","sha256":"04793a657e19723a19c0577c8010666c1bccf4edab6246e77f5b94875625db7a"},{"path":"RootEightPhaseThirtyFiveHeads/original/compile.log","sha256":"bdb8fa948a30b850a77b9e0432fd964c9cee822eaa9a78a9101e31ed6b61024d"},{"path":"RootEightPhaseThirtyFiveHeads/original/extraction_binding.json","sha256":"3c0cc29561d88d1b14b87c19106f0a9b3189c13b01475a895bc04cf5a5e77ed4"},{"path":"RootEightPhaseThirtyFiveHeads/original/gate_target.json","sha256":"9e9f0654cfa687bcee87b0f4123e8ce29443bbafaf1f57cdfb42d55b5c402359"},{"path":"RootEightPhaseThirtyFiveHeads/RootEightPhaseThirtyFiveHeads.lean","sha256":"3c01725f9bd8ad0c303c8c648cafc5b4d2f2fc8bf8f6b9cc5fa48e72e345ee97"},{"path":"RootEightPhaseThirtyFiveHeads/repair.json","sha256":"cbadbbbdb99aa64b089cf6347a5d7e66bd04f7a0d1b82a0133e5d8127e32d43f"},{"path":"RootEightPhaseTwentyNineNineEdges/original/RootEightPhaseTwentyNineNineEdges.lean","sha256":"632e27805746574655c881d138b65e82051c3572f0879404157edbf691ca2f56"},{"path":"RootEightPhaseTwentyNineNineEdges/original/receipt.json","sha256":"c1fb16d0b0340bd03cf773b38388fde6c915f9a8e08bc32583269235045212e7"},{"path":"RootEightPhaseTwentyNineNineEdges/original/compile.log","sha256":"2b860d69885f244fa470c5ec76ee0b29148ba14cf894b1ade09fa202983eea89"},{"path":"RootEightPhaseTwentyNineNineEdges/original/extraction_binding.json","sha256":"cd2b0ea3063b6f0c2a189d93f4ddf366e5a59709a66ffef1874c52ec075f3c72"},{"path":"RootEightPhaseTwentyNineNineEdges/original/gate_target.json","sha256":"5eb679037e4535dff488418c3c7c3e3c497d7d0425cba2446ef7002115aca4c4"},{"path":"RootEightPhaseTwentyNineNineEdges/RootEightPhaseTwentyNineNineEdges.lean","sha256":"a685e6048febef663d3a4508ea1dd6ec875dba0292b0aa0c8c3bde883d61db91"},{"path":"RootEightPhaseTwentyNineNineEdges/repair.json","sha256":"f14af5a8f1825d082252828612d38e3b78416f34484e8ebf319990560752ea73"}]
normalized=[]
for row in expected:
 p=root/row['path']; b=p.read_bytes()
 if hashlib.sha256(b).hexdigest()!=row['sha256']:
  assert b.endswith(b'\n') and hashlib.sha256(b[:-1]).hexdigest()==row['sha256'],row['path']
  p.write_bytes(b[:-1]);normalized.append(row['path'])
rows=[]
for name in ['RootEightPhaseThirtyFiveHeads','RootEightPhaseTwentyNineNineEdges']:
 d=root/name; old=(d/'original'/(name+'.lean')).read_text(); new=(d/(name+'.lean')).read_text(); m=json.loads((d/'repair.json').read_text())
 before=m['literal_replacement']['before'];after=m['literal_replacement']['after']
 assert old.count(before)==1 and new.count(after)==1
 assert old.replace(before,after)==new and new.replace(after,before)==old
 headers=lambda s:re.findall(r'^(?:private )?theorem [A-Za-z0-9_]+[\s\S]*?:= by',s,re.M)
 assert headers(old)==headers(new)
 assert re.findall(r'^(?:import|set_option) .*',old,re.M)==re.findall(r'^(?:import|set_option) .*',new,re.M)
 assert not re.search(r'\b(sorry|admit|axiom)\b',new)
 receipt=json.loads((d/'original/receipt.json').read_text());log=(d/'original/compile.log').read_bytes()
 assert hashlib.sha256(log).hexdigest()==receipt['steps'][0]['log_sha256']
 assert hashlib.sha256(old.encode()).hexdigest()==receipt['source_sha256']
 diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original/'+name+'.lean',tofile=name+'.lean'))
 (d/'proof_only.diff').write_text(diff)
 rows.append({'module':name,'all_headers':len(headers(new)),'public_headers':m['public_header_count'],'source_sha256':hashlib.sha256(new.encode()).hexdigest(),'diff':diff,'diff_sha256':hashlib.sha256(diff.encode()).hexdigest(),'exact_forward_inverse':True,'original_receipt_log_bound':True})
print(json.dumps({'status':'PASS_DATA_ONLY','normalized_staging_copies':normalized,'rows':rows,'compiler_calls':0,'checker_calls':0,'numeric_queries':0}))
