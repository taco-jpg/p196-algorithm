from pathlib import Path
import hashlib,json,zipfile
root=Path('/tmp/p196_completion28_repairs_root_review');root.mkdir(exist_ok=True)
cap=Path('/tmp/p196_completion28_transport1_cap_repairs')
tail=Path('/workspace/scratch/ffba608bf883/provenance/completion28_transport1_tail_repairs')
archive=Path('/tmp/p196_completion28_transport1_terminal_51735367690/P196_Completion28_Transport1_Original_51735367690.zip')
changes={
'RootEightPhaseFifteenNineSecond':[('(by simpa [bounded] using hT)','(fun y hy => hT y (List.mem_reverse.mp hy))')],
'RootEightPhaseFifteenNineLater':[('    rw [reverse_digits_cons,reverse_digits_cons,hKrev]\n    change','    rw [reverse_digits_cons,reverse_digits_cons,hKrev]\n    simp only [Nat.zero_add]\n    change'),('(by simpa [bounded] using hUH)','(fun x hx => hUH x (List.mem_reverse.mp hx))')],
'RootEightPhaseFifteenTwelveZeroLater':[('(by simpa [bounded] using hUH)','(fun x hx => hUH x (List.mem_reverse.mp hx))')],
'RootEightPhaseThirtyFiveHeads':[('(by simpa [bounded] using hU)','(fun x hx => hU x (List.mem_reverse.mp hx))')],
'RootEightPhaseTwentyNineNineEdges':[('      change (phase28Prefix [u]).getLastD 0=((9::T)++[10]).getLastD 0 at hlast\n      rcases','      change (phase28Prefix [u]).getLastD 0=((9::T)++[10]).getLastD 0 at hlast\n      rw [List.getLastD_concat] at hlast\n      rcases')]}
sha=lambda s:hashlib.sha256(s if isinstance(s,bytes) else s.encode()).hexdigest()
rows=[]
with zipfile.ZipFile(archive) as z:
 gate=json.loads(z.read('new_target_gate/receipt.json'))
 for mod,delta in changes.items():
  d=(cap if (cap/mod).exists() else tail)/mod
  new=(d/(mod+'.lean')).read_text()
  old=z.read('lean/P196/UniformCapLeftTailDynamics/'+mod+'.lean').decode()
  current=old
  for before,after in delta:
   assert current.count(before)==1,(mod,before,current.count(before))
   current=current.replace(before,after)
  assert current==new,mod
  target=next(t for t in gate['targets'] if t['module'].endswith('.'+mod))
  assert target['status']=='FAILED_NOT_ACCEPTED'
  assert sha(old)==target['source_sha256']
  rp=target['builder_receipt'].split('/p196_exact417_completion28/',1)[1]
  receipt=json.loads(z.read(rp))
  log=receipt['steps'][0]['log'].split('/p196_exact417_completion28/',1)[1]
  assert receipt['steps'][0]['exit_code']!=0
  assert sha(z.read(log))==receipt['steps'][0]['log_sha256']
  assert (d/'original/compile.log').read_bytes()==z.read(log)
  rows.append({'module':target['module'],'old_sha256':sha(old),'new_sha256':sha(new),'new_bytes':len(new.encode()),'endpoints':target['endpoints'],'public_statements_imports_options_unchanged':True,'proof_only_replacements':len(delta),'actual_failed_receipt_sha256':target['builder_receipt_sha256'],'actual_compile_log_sha256':sha(z.read(log))})
report={'schema':'p196-completion28-five-repair-independent-root-review/v1','status':'PASS_NARROW_SOURCE_DELTA_NATIVE_PENDING','source_commits':{'cap':'1cbdf3fc27c8dcd84acb061292f439a83d32d6db','tail':'8751bc4c1ecbf014dd4810cddb4cfb238a4ec6b0'},'original_run':51735367690,'original_job':159933661420,'accepted_count_unchanged':426,'modules':rows,'findings':['Four reverse boundedness failures are corrected by exact pointwise List.mem_reverse transport; no arithmetic premise changes.','The NineLater definitional-equality failure is corrected by normalizing Nat.zero_add before the unchanged change goal.','NineEdges rewrites getLastD_concat before broad simplification can unfold getLastD; the unchanged terminal equations become contradictions.','All bytes outside six listed proof edits match original hosted source, including public theorem statements, imports, options and endpoint audits.'],'compiler_calls':0,'checker_calls':0,'accepted_proof_reruns':0,'p196_decided':False}
(root/'review.json').write_text(json.dumps(report,indent=2,sort_keys=True)+'\n')
print(json.dumps({'status':report['status'],'modules':len(rows),'endpoints':sum(len(x['endpoints']) for x in rows),'review_sha256':sha((root/'review.json').read_bytes()),'replacements':sum(x['proof_only_replacements'] for x in rows)}))
