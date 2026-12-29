import hashlib,json,pathlib,re
P=pathlib.Path('/tmp/p196-root95-1413-repair-review')
I=json.loads((P/'INPUTS.json').read_text())
J=json.loads(pathlib.Path('/tmp/p196-root95-final-three-inputs/1413_INPUTS.json').read_text())
old,new,audit=J['source'],I['source'],I['audit'];R=I['repair'];peer=J['peer']
def pin(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest())
checks=[]
def check(name,value):
    checks.append(dict(name=name,passed=bool(value)))
    assert value,name
check('old source exact79894a33',pin(old.encode())==R['before']=={k:peer['source'][k] for k in ['bytes','sha256','git_blob']})
check('new source exact70dcf115',pin(new.encode())==R['after'] and R['after']['git_blob']=='70dcf115636a7170259f3d5da7e5d000f590c20c')
check('audit exacte82a63f7 and literal original',audit==J['audit'] and pin(audit.encode())==R['audit'])
check('distinct old whole review retained',peer['checks_passed']==55 and peer['checks_failed']==0 and peer['status']=='SOURCE_API_PASS_NATIVE_PENDING')
check('exactly two proof frames',len(R['frames'])==2)
forward=old
for i,f in enumerate(R['frames']):
    check('unique original frame'+str(i),forward.count(f['before'])==1)
    forward=forward.replace(f['before'],f['after'])
check('complete forward transformation',forward==new)
back=new
for i,f in enumerate(reversed(R['frames'])):
    check('unique repaired frame'+str(i),back.count(f['after'])==1)
    back=back.replace(f['after'],f['before'])
check('complete reverse transformation',back==old)
check('imports and open namespace declarations literal',re.findall(r'^(?:import|open) .+$',old,re.M)==re.findall(r'^(?:import|open) .+$',new,re.M))
check('all compiler source options literal',re.findall(r'^set_option .+$',old,re.M)==re.findall(r'^set_option .+$',new,re.M))
full=next(iter(peer['raw_public_types']));short=full.rsplit('.',1)[1]
raw=lambda s:re.search(r'^theorem '+short+r'([\s\S]*?)\s*:=',s,re.M).group(1).rstrip()
check('whole2892-byte public contract literal',raw(old)==raw(new)==peer['raw_public_types'][full] and len(raw(new).encode())==2892)
check('whole imported type exact','example'+raw(new)+' :=' in audit)
check('seven explicit callers unchanged',len(peer['argument_order'][full])==7 and full+' '+' '.join(peer['argument_order'][full]) in audit)
helper=re.search(r'^private theorem equal_third_ports_select([\s\S]*?)(?=\ntheorem )',new,re.M).group(0).rstrip()
check('new helper is ordinary Nat scalar only','(z v a b u c : Nat) (same : a=b)' in helper and not any(x in helper for x in ['Canonical','columnSum','carry','orbit']))
check('only two impossible branch eliminations',helper.count('omega')==2 and '· exact h' in helper)
check('same scalar a=b is preserved from physical ports','exact ha.symm.trans high3' in old and 'exact ha.symm.trans high3' in new)
check('one exact scalar application','exact equal_third_ports_select z v a b u c same choices' in new)
check('no forbidden proof mechanisms',not re.search(r'\b(sorry|admit|native_decide|axiom)\b',re.sub(r'/-[\s\S]*?-/', '',new)))
original=pathlib.Path('/tmp/p196-root95-final-three-run-1/p196-root95-evidence/targets/FourteenThirteenZeroNineIncoming')
result=json.loads((original/'RESULT.json').read_text())
compile_stage=result['stages'][0]
check('exact measured original failed noobject',result['status']=='FAILED' and not result['accepted'] and result.get('object') is None and compile_stage['timed_out'] and compile_stage['returncode']==-9 and compile_stage['elapsed_seconds']==300.1150524349996)
check('original source audit match reviewed inputs',all(result['source'][k]==R['before'][k] and result['audit'][k]==R['audit'][k] for k in ['bytes','sha256','git_blob']))
check('empty measured logs retained',(original/'compile.stdout.log').read_bytes()==b'' and (original/'compile.stderr.log').read_bytes()==b'')
report=dict(schema='p196-independent-source-api-review-v1',status='SOURCE_API_PASS_NATIVE_PENDING',independent=True,reviewer='/root',source_author='/root/receiver_review',reviewed_commit='624c173061b2205ee00bcdd63b036e0e20643b52',source_author_final='624c173061b2205ee00bcdd63b036e0e20643b52',module=peer['module'],source=pin(new.encode()),audit=pin(audit.encode()),endpoints=[full],raw_public_types={full:raw(new)},argument_order=peer['argument_order'],full_endpoint_count=1,explicit_caller_argument_count=7,new_private_helper=helper,original_review=dict(commit='afe11abb1e5b62a9f8580e71747b9ed7fe34a3be',git_blob='bbcc6ec9f2dc85ef68f73e85f3220a4626b1c20a',bytes=109342,sha256='a2a43c071d68a9c590d17370e41fac56a307a15cdac90d6b0f8620caa4ef3555',checks_passed=55,checks_failed=0),original_failure=dict(custody_commit='6f041ee16fb8ecbde1cc23b4abc8eb0193c2c71c',result=pin((original/'RESULT.json').read_bytes()),stage=compile_stage),checks=checks,checks_passed=sum(x['passed'] for x in checks),checks_failed=sum(not x['passed'] for x in checks),findings=['The same physical width-six reflection equality a=b excludes precisely the first two existing alternatives; the third full conjunction is returned unchanged.','The new helper quantifies six ordinary naturals and has no orbit/carry reinterpretation. Every original physical equality and all four coefficients in both predecessor rows are unchanged.','The empty original timeout stream does not identify its slow declaration. This repair is a concrete performance hypothesis, with no measured speedup claimed.'],accepted_provider_builds=0,accepted_provider_replays=0,native_invocations=0)
(P/'COMBINED_REVIEW.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps(dict(status=report['status'],passed=report['checks_passed'],failed=report['checks_failed'],report=pin((P/'COMBINED_REVIEW.json').read_bytes()))))
