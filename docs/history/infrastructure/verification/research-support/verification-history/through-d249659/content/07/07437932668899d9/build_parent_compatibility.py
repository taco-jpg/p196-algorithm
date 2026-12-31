"""Verify additive parent source/audit repairs; historical pending rows stay literal."""
from pathlib import Path
import hashlib,json,re
S=Path(__file__).resolve().parent
def dig(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
def norm(p):return dict(bytes=p['bytes'],sha256=p['sha256'],git_blob=p.get('git_blob',p.get('blob')))
def rec(p):return dict(relative_path=str(p.relative_to(S)),**dig(p.read_bytes()))
checks=[]
def check(ok,label):
 checks.append(dict(check=label,passed=bool(ok)))
 assert ok,label
def data(p,pin=None):
 b=p.read_bytes()
 if pin:check(dig(b)==norm(pin),'whole body '+str(p.relative_to(S)))
 return b
def apply(old,new,changes,label):
 current=old;steps=[]
 for edit in changes:
  a,b=edit['old'].encode(),edit['new'].encode();check(bool(a) and current.count(a)==1,label+' unique old edit')
  offset=current.index(a);current=current[:offset]+b+current[offset+len(a):]
  steps.append(dict(offset=offset,old=edit['old'],new=edit['new']))
 check(current==new,label+' whole forward exact')
 inverse=new
 for e in reversed(steps):
  a,b=e['old'].encode(),e['new'].encode();i=e['offset']
  check(inverse[i:i+len(b)]==b,label+' exact inverse fragment')
  inverse=inverse[:i]+a+inverse[i+len(b):]
 check(inverse==old,label+' whole inverse exact')
 return steps
def headers(b):
 s=b.decode();return [(m.group(1),s[m.start():s.index(':=',m.end())].strip()) for m in re.finditer(r'^theorem\s+(\w+)',s,re.M)]
plan=json.loads((S/'input/source_packet/dependency_plan.json').read_bytes())
froot=S/'input/inherited_fourth';broot=S/'input/inherited_boundary'
fC=json.loads((froot/'controls/config.json').read_bytes());bC=json.loads((broot/'controls/config.json').read_bytes())
name_record_path=broot/'input/name_repair/repair.json';name_record=json.loads(name_record_path.read_bytes())
name_review_path=broot/'peers/name_delta/report.json';name_review=json.loads(name_review_path.read_bytes())
clock_record_path=S/'input/thin_clock_repair/repair.json';clock_record=json.loads(clock_record_path.read_bytes())
clock_review_path=S/'input/thin_clock_repair/root_delta_review.json';clock_review=json.loads(clock_review_path.read_bytes())
check(name_review['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING' and name_review['reviewer']=='/root','completed independent spelling delta')
check(clock_review['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING' and clock_review['reviewer']=='/root','completed independent clock delta')
check(dig(clock_record_path.read_bytes())['git_blob']==clock_review['repair_record'],'clock peer exact record')
name_changes={x['key']:x for x in name_record['changes']}
f_review_path=froot/fC['source_repair']['root_narrow_review']['relative_path'];f_review=json.loads(f_review_path.read_bytes())
check(f_review['status']=='PASS_SOURCE_DELTA_NATIVE_PENDING' and f_review['reviewer']=='/root','completed independent Fourth delta')
parents={}
for tag,module,root,target_index in [('fourth','P196.Direct196Overflow.BSixFourteenFifteenFourth',froot,0),('boundary','P196.Direct196Overflow.BSixFourteenFifteenBoundary',broot,0),('thin','P196.Direct196Overflow.BThirteenNineElevenBoundary',broot,1)]:
 original=plan['pending_parents'][module]
 check(original['status']=='SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE',tag+' frozen pending marker literal')
 if tag=='fourth':
  oldsrc=S/'input/source_packet/reference/fourth/source.lean';oldaud=S/'input/source_packet/reference/fourth/audit.lean'
  selectedsrc=froot/fC['targets'][0]['source_path'];selectedaud=froot/fC['targets'][0]['audit_path']
  source_changes=[dict(old=f_review['exact_deleted_line'],new='')];audit_changes=[]
  records=[rec(froot/fC['source_repair']['repair_record']['relative_path'])];reviews=[rec(f_review_path)]
 elif tag=='boundary':
  oldsrc=S/'input/source_packet/reference/boundary/BSixFourteenFifteenBoundary.lean';oldaud=S/'input/source_packet/reference/boundary/BSixFourteenFifteenBoundary.full5.audit.lean'
  selectedsrc=broot/bC['targets'][0]['source_path'];selectedaud=broot/bC['targets'][0]['audit_path']
  source_changes=name_changes['core']['edits'];audit_changes=name_changes['core_audit']['edits']
  records=[rec(name_record_path)];reviews=[rec(name_review_path)]
 else:
  oldsrc=S/'input/source_packet/reference/boundary/BThirteenNineElevenBoundary.lean';oldaud=S/'input/source_packet/reference/boundary/BThirteenNineElevenBoundary.full2.audit.lean'
  selectedsrc=S/'input/thin_clock_repair/BThirteenNineElevenBoundary.lean';selectedaud=broot/bC['targets'][1]['audit_path']
  source_changes=clock_record['changes'];audit_changes=name_changes['thin_audit']['edits']
  records=[rec(name_record_path),rec(clock_record_path)];reviews=[rec(name_review_path),rec(clock_review_path)]
 ob,oa=data(oldsrc,original['source']),data(oldaud,original['audit'])
 sb,sa=data(selectedsrc),data(selectedaud)
 if tag=='thin':
  check(dig(sb)==norm(clock_record['selected'])==norm(clock_review['new_source']),'thin selected complete source')
  check(dig(ob)==norm(clock_record['original'])==norm(clock_review['old_source']),'thin original complete source')
  check(dig(sa)==norm(clock_record['audit_unchanged']),'thin audit remains selected spelling repair')
 else:
  target=(fC if tag=='fourth' else bC)['targets'][target_index]
  check(dig(sb)==norm(target['source']) and dig(sa)==norm(target['audit']),tag+' accepted target selection')
 source_steps=apply(ob,sb,source_changes,tag+' source');audit_steps=apply(oa,sa,audit_changes,tag+' audit')
 check(headers(ob)==headers(sb),tag+' every full public theorem header literal')
 for pattern,label in [(r'^\s*import\s+(.+)$','imports'),(r'^set_option (.+)$','options'),(r'^#print axioms (.+)$','source axiom endpoints')]:
  check(re.findall(pattern,ob.decode(),re.M)==re.findall(pattern,sb.decode(),re.M),tag+' '+label+' literal')
 check(re.findall(r'^#print axioms (.+)$',oa.decode(),re.M)==re.findall(r'^#print axioms (.+)$',sa.decode(),re.M),tag+' full audit axiom endpoints literal')
 parents[module]=dict(tag=tag,original_pending_parent=original,original_source=rec(oldsrc),selected_source=rec(selectedsrc),original_audit=rec(oldaud),selected_audit=rec(selectedaud),source_edits=source_steps,audit_edits=audit_steps,repair_records=records,independent_reviews=reviews,public_theorem_headers_literal=True,imports_options_endpoints_literal=True,predicate_body_qualification='Only the retained parent declaration is spelled absolutely in the core predicate and matching audit. Intended declaration unchanged; no byte-literal predicate claim.' if tag=='boundary' else 'Complete public predicate bodies unchanged.',native_qualification='Fourth and boundary core actual acceptance is joined separately. The thin repair remains source-only until its own original four-gate outcome is attached.')
result=dict(schema='p196.root105.d9-parent-repair-compatibility.v1',status='EXACT_FORWARD_INVERSE_AND_COMPLETED_DELTAS_NO_NATIVE',frozen_plan=rec(S/'input/source_packet/dependency_plan.json'),parents=parents,checks=checks,passed=sum(x['passed'] for x in checks),failed=sum(not x['passed'] for x in checks),original_pending_rows_changed=0,new_target_sources_changed=0,new_target_audits_changed=0,native_actions=0,provider_rebuilds=0,provider_replays=0)
out=S/'input/parent_repair_compatibility.json';assert not out.exists();out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(dict(status=result['status'],passed=result['passed'],failed=result['failed'],file=rec(out))))
