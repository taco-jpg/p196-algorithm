#!/usr/bin/env python3
"""One data-only reviewer correction; no candidate code or proof execution."""
import ast,hashlib,json,pathlib,re
D=pathlib.Path('/workspace/scratch/da84c8fe8002/recovery245/original243/review390')
S=D/'sanitized'
def identity(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
old=json.loads((D/'COMPARISONS.json').read_bytes())
assert old['total']==33 and old['passed']==32
assert [c['name'] for c in old['checks'] if not c['pass']]==['source_and_literal_audit_query_order']
runner=(S/'control/HOSTED_RUNNER.py').read_text()
tree=ast.parse(runner)
spec=next(ast.literal_eval(n.value)[0] for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='TARGETS' for t in n.targets))
src=(S/'source/OneEightLow111FourLowerBaseFourReturn.lean').read_text()
aud=(S/'source/OneEightLow111FourLowerBaseFourReturnAudit.lean').read_text()
srcns='P196.Research.OneEightLow111FourLowerBaseFourReturn'
audns='P196.Research.OneEightLow111FourLowerBaseFourReturnAudit'
names=['same_upper_four_low110_has_finite_matched_exit','same_four_lower_base_four_next_support','same_small_low110_four_six_eleven_complete_lower_return']
srccommands=re.findall(r'(?m)^#(?:check|print axioms)\s+.+$',src)
audcommands=re.findall(r'(?m)^#(?:check|print axioms)\s+.+$',aud)
sq=sum(([['check',srcns+'.'+n],['axioms',srcns+'.'+n]] for n in names),[])
aq=sum(([['check',audns+'.literal_'+n],['axioms',audns+'.literal_'+n]] for n in names),[])
ok=re.findall(r'(?m)^namespace\s+(\S+)',src)==[srcns] and re.findall(r'(?m)^namespace\s+(\S+)',aud)==[audns] and srccommands==spec['source_commands'] and audcommands==spec['audit_commands'] and sq==spec['source_queries'] and aq==spec['audit_queries'] and len(srccommands)==len(audcommands)==6
result={'schema':'p196-agent390-original243-focused-query-namespace-correction-v1','original_comparisons':identity((D/'COMPARISONS.json').read_bytes()),'original_32_successes_reused_without_rerun':32,'corrected_comparison':{'name':'source_and_literal_audit_query_order','pass':ok,'source_namespace':srcns,'audit_namespace':audns,'source_commands':srccommands,'audit_commands':audcommands,'source_queries':sq,'audit_queries':aq},'correction':'The reviewer reused the prior244 LiteralAudit namespace suffix. The original243 audit literally declares its module Audit namespace. Its six commands and six fully qualified queries already agree with the original runner. Only the reviewer expectation changes; all original source/audit/controller bytes stay literal.','effective_total':33,'effective_passed':32+int(ok),'all_effective_pass':ok,'original_failed_comparison_retained':True,'candidate_changes':0,'native_calls':0,'PREPARE_calls':0,'downloads':0}
raw=(json.dumps(result,ensure_ascii=False,indent=2)+'\n').encode()
(D/'FOCUSED_QUERY_CORRECTION.json').write_bytes(raw)
print(json.dumps({'report':identity(raw),'effective_passed':result['effective_passed'],'effective_total':33,'all_effective_pass':ok}))
