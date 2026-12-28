from pathlib import Path
import re,json,hashlib
p=Path('/workspace/scratch/uniform-lower-ancestor-filter-scalar-repair174/packet');f=Path('/workspace/scratch/uniform-lower-ancestor-filter-first-failure174/packet/source');o=Path('/workspace/scratch/root468-ancestor-repair-review175')
d=json.loads((p/'EXACT_SOURCE_CORRECTION.json').read_text());s=(p/'LowerLongExitAncestorFilter.lean').read_text();old=(f/'LowerLongExitAncestorFilter.lean').read_text();audit=(p/'LowerLongExitAncestorFilterAudit.lean').read_bytes()
checks={}
def need(k,v):checks[k]=bool(v);assert v,k
z=s
for row in reversed(d['operations']):
 need('unique_inverse_'+str(len(checks)),z.count(row['new'])==row['count']==1);z=z.replace(row['new'],row['old'],1)
need('full_inverse_to_actual_failed_source',z==old)
need('audit_exact_failed_attempt',audit==(f/'LowerLongExitAncestorFilterAudit.lean').read_bytes())
def headers(t):
 out={}
 for m in re.finditer(r'(?m)^(?:private )?theorem (\w+)',t):out[m[1]]=t[m.end():].split(':=',1)[0]
 return out
before=headers(old);after=headers(s);need('all11_original_headers_exact',len(before)==11 and all(after.get(k)==v for k,v in before.items()))
added=set(after)-set(before);need('exact_three_new_private_interfaces',added=={'matched_high_next_upper_scalar','four_next_values_scalar','four_predecessor_pairs_scalar'} and all('private theorem '+k in s for k in added))
actual=next(k for k in before if k.startswith('same_u26_'))
need('whole_actual_proof_exact',s.split('theorem '+actual,1)[1]==old.split('theorem '+actual,1)[1])
need('helper_insert_exact',(p/'NEW_SCALAR_HELPERS.lean.txt').read_text().strip() in s)
need('no_untrusted_tokens',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',s+audit.decode()))
r={'schema':1,'status':'PASS_ROOT_PROOF_ONLY_REPAIR_COMPARISON','checks':checks,'count':len(checks),'original_headers':len(before),'new_private_helpers':sorted(added),'public_type_changes':0,'actual51_body_changes':0,'audit_byte_changes':0,'author25_488_rerun':False,'native_runs':0}
(o/'ROOT_EXACT_REPAIR_REVIEW.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r))
