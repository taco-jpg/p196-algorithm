from pathlib import Path
import ast,hashlib,json,re
R=Path('/workspace/scratch/ab208c869d0b/research_cache/ordinary_nine_prefix_r1')
raw=(R/'SOURCE_PACKET.json').read_text();p=json.loads(raw);rows=p['files'];f={x['path']:x['content'] for x in rows};checks=[]
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def check(n,v):
 checks.append({'check':n,'status':'PASS' if v else 'FAIL'})
 if not v:raise AssertionError(n)
check('exact repair packet',pin(raw)=={'bytes':23955,'sha256':'02880be7b3d17e8ffc934bcbbca8c970c867e236b46789c41b7a467a60928ab8','git_blob':'fa509ae72ba93b2721492a6914741bf6cc8a563b'})
check('all eight original/repair files',len(rows)==len(f)==8)
for x in rows:check('exact file '+x['path'],pin(x['content'])=={k:x[k] for k in ['bytes','sha256','git_blob']})
base=json.loads((R.parent/'ordinary_nine_prefix_controller/ORDINARY_NINE_PREFIX_CONTROLLER_PACKET.json').read_text())['files']
src=f['Q1127161716OrdinaryNinePrefix.lean.txt'];audit=f['ImportedAudit.lean.txt'];oldsrc=f['original/Q1127161716OrdinaryNinePrefix.lean.txt'];oldaudit=f['original/ImportedAudit.lean.txt']
m=json.loads(f['ENDPOINTS.json']);om=json.loads(f['original/ENDPOINTS.json']);repair=json.loads(f['REPAIR.json']);line='open DecimalPrefixObstruction\n'
check('original source exact reviewed candidate',oldsrc==base['sources/Q1127161716OrdinaryNinePrefix.lean.txt'])
check('original audit exact reviewed candidate',oldaudit==base['audits/Q1127161716OrdinaryNinePrefix.lean.txt'])
check('original metadata exact reviewed candidate',f['original/ENDPOINTS.json']==base['owner-endpoints.json'])
check('source sole30-byte line deletion',len(line.encode())==30 and oldsrc.count(line)==1 and src==oldsrc.replace(line,''))
check('audit sole30-byte line deletion',oldaudit.count(line)==1 and audit==oldaudit.replace(line,''))
check('exact source3782',pin(src)==m['source'] and pin(src)['sha256']=='701aa35aeeb9f470d92f6257930117f9adcd34041a5c8505bc6d4b45e930ec8b')
check('exact audit1901',pin(audit)==m['audit'] and pin(audit)['sha256']=='adcb478c1bb1d79ed78d1899f693dc0d30590b4d233da92f699e91ac09ba28c8')
check('all declaration bodies exact',src[src.index('def OrdinaryNinePorts'):]==oldsrc[oldsrc.index('def OrdinaryNinePorts'):])
check('full1 type examples unchanged',m['type_examples']==om['type_examples'])
check('endpoint imports unchanged',m['endpoints']==om['endpoints'] and m['imports']==om['imports'])
check('audit header only removed line',m['audit_header']==om['audit_header'].replace(line,''))
check('only documentary metadata fields changed',{k for k in m if m[k]!=om[k]}=={'source','audit','audit_header','status'})
check('protected options unchanged',re.findall(r'^set_option .*$',src,re.M)==re.findall(r'^set_option .*$',oldsrc,re.M))
check('native audit renderer',m['audit_header']+'\n'.join(m['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in m['endpoints'])==audit)
check('canonical audit renderer',m['audit_header']+m['type_examples'][0].rstrip()+'\n\n'+''.join('#print axioms '+n+'\n' for n in m['endpoints'])==audit)
check('batched full1 layout',m['audit_layout']=='batched' and len(m['endpoints'])==len(m['type_examples'])==1)
guard={};exec(compile(base['lean_source.py'],'unchanged_guard.py','exec'),guard)
check('unchanged source guard identity',pin(base['lean_source.py'])['sha256']=='95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764')
for n,s in [('source',src),('audit',audit)]:
 clean=guard['strip'](s);check('protected guard '+n,not list(guard['banned_matches'](clean)) and not list(guard['meta_matches'](clean)))
check('same direct source import',guard['imports'](src)==guard['imports'](oldsrc)==['P196.Direct196Nongrowth.Q1127161716NineTailStep'])
check('same direct audit import',guard['imports'](audit)==guard['imports'](oldaudit)==[m['module']])
check('no remaining unknown namespace occurrence','DecimalPrefixObstruction' not in src and 'DecimalPrefixObstruction' not in audit)
foundation=(R.parent/'r5_review_dependencies/LychrelDigitSums.lean.txt').read_text()
check('held accepted Foundation exact',pin(foundation)['sha256']=='ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')
declared=set(re.findall(r'^namespace ([A-Za-z0-9_.]+)',foundation,re.M))
for n in ['DecimalDigits','FoldedDecimal','Lychrel196','OverflowCarryNormalization','CarryHistory']:check('remaining open namespace '+n,n in declared)
check('removed namespace absent from minimal parent','namespace DecimalPrefixObstruction' not in foundation and 'namespace DecimalPrefixObstruction' not in base['owner-source/context/Q1127161716NineTailStep.accepted.lean.txt'])
check('original failure identity documentary match',repair['original_candidate']=='aba9e7050b8575ca57faeabc8ab8b62b62656fd5' and repair['original_carrier']=='cae81a89432afa5db43a6176687c1cd4f1bbfaac' and repair['run']==51865157908)
ast.parse(f['build_repair.py']);check('pure text repair generator AST only',True)
custody=R.parent/'original_ordinary_prefix_aba9';ledger_raw=(custody/'original_intake_ledger.json').read_text();ledger=json.loads(ledger_raw)
check('exact sole-verifier custody ledger',pin(ledger_raw)['bytes']==32890 and pin(ledger_raw)['sha256']=='10012d2e21e409ce5286264b344da7e52b2f0e09120202bb831f6638587752f4')
log_rel='modules/00-Q1127161716OrdinaryNinePrefix/evidence/compile.log';log=json.loads((custody/'raw'/(log_rel+'.response.json')).read_text())['content']
log_pin=ledger['failure_files'][log_rel]
check('exact retained original compile log',pin(log)=={k:log_pin[k] for k in ['bytes','sha256','git_blob']})
check('sole actual namespace diagnostic',log.count('error:')==1 and "lean:6:5: error: unknown namespace 'DecimalPrefixObstruction'" in log)
actual_source=json.loads((custody/'raw/actual-files/P196/Direct196Nongrowth/Q1127161716OrdinaryNinePrefix.lean.response.json').read_text())['content']
check('actual failed source identical to preserved original',actual_source==oldsrc)
check('genuine failure carrier retained',log_pin['commit']==repair['original_carrier'] and '/51865157908_1/' in log_pin['path'])
findings=[
 'The repaired source differs from the frozen candidate by exactly one30-byte deletion: the unused open DecimalPrefixObstruction line. The reverse insertion reproduces the exact original3812-byte source.',
 'The audit differs by the identical30-byte header deletion. Its full imported type example, endpoint application, and axiom-print line are unchanged; the reverse insertion reproduces all1931 original bytes.',
 'Both predicate definitions, the private step helper, the complete induction theorem, every statement and proof body, and the source options remain byte-identical.',
 'The minimal closure is unchanged: Foundation and the accepted NineTailStep dependency. The removed namespace is absent from the exact held source context, while every remaining opened namespace is declared in accepted Foundation.',
 'The source imports only NineTailStep, and the audit imports only the target. No heavier import, alternate instance, custom elaborator, axiom, native_decide, or source-guard exception is introduced.',
 'Metadata changes only source/audit pins, the audit-header deletion, and documentary status. Both full1 audit renderers reproduce the repaired1901-byte audit exactly.',
 'The exact existing verifier ledger32890/10012d2e, original source, and302-byte compile log were independently matched from retained local custody. The sole diagnostic is the unknown namespace at6:5. No original network intake or proof process was repeated.',
 'This is a limited static source-delta/API/full1 review with no further correction requested. The original remains unaccepted and the repair remains native-pending; no proof execution, dependency rebuild, ref mutation, or new arithmetic claim was performed.'
]
report={'schema':'p196-independent-source-repair-review-v1','reviewer':'support_witness_lean','verdict':'PASS_LIMITED_R1_SOURCE_DELTA_FULL1_NATIVE_PENDING','module':m['module'],'repair_packet':pin(raw),'original_candidate':repair['original_candidate'],'original_carrier':repair['original_carrier'],'original_run':repair['run'],'original_source':pin(oldsrc),'original_audit':pin(oldaudit),'source':pin(src),'audit':pin(audit),'metadata':pin(f['ENDPOINTS.json']),'removed_line':line,'declared_change':'Delete the same unused unknown namespace open line from source and audit header only.','checks':checks,'check_count':len(checks),'findings':findings,'finding_count':len(findings),'full_type_example_unchanged':m['type_examples'][0],'failure_custody':{'method':'Reuse exact verification_route local custody; no original reintake.','ledger':pin(ledger_raw),'compile_log_descriptor':log_pin,'compile_log':log,'original_accepted':False},'validation':{'static_python_executed':True,'protected_guard_executed':True,'all_public_types_and_proofs_unchanged':True,'new_native_executions':0,'old_native_executions':0,'new_imports':False,'refs_modified':False}}
out=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(R/'support_source_review.json').write_text(out)
summary={'checks':len(checks),'findings':len(findings),'report':pin(out),'source':pin(src),'audit':pin(audit)};(R/'SUPPORT_REVIEW_PIN.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps(summary,indent=2))
