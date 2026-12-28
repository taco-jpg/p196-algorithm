import base64,gzip,hashlib,json,pathlib,shutil
B=pathlib.Path(__file__).resolve().parent;P=B/'packet';assert not P.exists();P.mkdir()
def fp_bytes(x):return {'bytes':len(x),'sha256':hashlib.sha256(x).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(x)).encode()+b'\0'+x).hexdigest(),'mode':'100644'}
def fp(p):return fp_bytes(pathlib.Path(p).read_bytes())
def put(n,x):(P/n).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
r=json.loads((B/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT'
assert len(r['stages'])==3 and all(s['returncode']==0 and not s['timed_out'] for s in r['stages'])
assert fp(B/'FrameHighExitNext.olean')==r['object']
m=json.loads((B/'PUBLIC_INTERFACES.json').read_text());old=json.loads(pathlib.Path('/workspace/scratch/root64-normal-one-fourteen-complete-0001/PUBLIC_INTERFACES.json').read_text())['same_u26_nine_one_fourteen_complete_ports'];cur=m['same_u26_nine_one_fourteen_future_restrictions']
assert old['argument_names']==cur['argument_names'] and len(cur['argument_names'])==51
old_prefix,old_conclusion=old['header'].rsplit(' :\n',1);new_prefix,new_conclusion=cur['header'].rsplit(' :\n',1)
assert old_prefix.replace('same_u26_nine_one_fourteen_complete_ports','same_u26_nine_one_fourteen_future_restrictions',1)==new_prefix
assert new_conclusion.strip().startswith('('+old_conclusion.strip()+') ∧')
assert len(m['frame_high_exit_next_restrictions']['argument_names'])==11
for path in sorted(B.iterdir()):
    if path.is_file() and path.suffix!='.olean' and path.name!='PACKET_MANIFEST.json':shutil.copy2(path,P/path.name)
put('ORIGINAL51_PRESERVATION.json',{'schema':1,'parent_commit':'bb301b76aa8292d722c9cb9a6a3746d91d17971b','parent_header':old['header'],'new_header':cur['header'],'exact_same51':True,'complete_parent_conclusion_retained':True,'new_caller_premises':0})
payload=(B/'FrameHighExitNext.olean').read_bytes();compressed=gzip.compress(payload,mtime=0);parts=[]
for i in range(0,len(compressed),300000):
    name=f'object_segments/part-{i//300000:04d}.txt';raw=compressed[i:i+300000];text=base64.b64encode(raw).decode()+'\n';(P/name).parent.mkdir(exist_ok=True);(P/name).write_text(text);parts.append({'path':name,'decoded':fp_bytes(raw),'text':fp_bytes(text.encode())})
assert gzip.decompress(b''.join(base64.b64decode((P/x['path']).read_text(),validate=False) for x in parts))==payload
put('OBJECT_ENCODING.json',{'schema':1,'codec':'gzip-mtime0-base64-segments','object':fp_bytes(payload),'compressed':fp_bytes(compressed),'parts':parts})
put('COMPONENT_REPORT.json',{'schema':1,'status':'THREE_PASS_CONDITIONAL_GENERIC11_AND_ACTUAL51','source':r['source'],'audit':r['audit'],'object':r['object'],'public_interfaces':m,'dependency_count':r['dependency_count'],'actual_stages':r['stages'],'axioms':r['axioms'],'new_result':{'14_excludes_next':[3,8,12,17],'15_excludes_next':[2,7,11,16],'16_excludes_next':[1,6,10,15]},'mechanism':'The excluded pairs force B at the following column to8or13 with lower B carry0; either value forces the final row above9 for every allowed C carry. All displayed constraints are derived on the SAME arrays.','exploratory_table_scope':'EXPLORATORY_ROWS.json is a finite necessary scalar projection only; surviving rows are not asserted realizable. Only the exclusion theorem and its actual51 consumer are claimed.','novelty_checked_against_children':{'cap_continuation':'No public q-only Frame14/15/16 supplier; normalQ16 ancestor theorem does not apply to U29fourteen.','audit_existing':'Its complementary lowQ1/B0/lowB0 future16 theorem does not apply to this lowQ0/B9/lowB1 Frame.'},'full_original196_endpoint_compiled':False,'global_closure':False,'independent_peer_pending':True,'accepted_pool_change':0,'old_provider_calls':0,'P196':'UNDECIDED'})
manifest={str(p.relative_to(P)):fp(p) for p in sorted(P.rglob('*')) if p.is_file()};(B/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps({'files':len(manifest),'bytes':sum(v['bytes'] for v in manifest.values()),'object':r['object'],'stage_seconds':[s['seconds'] for s in r['stages']]}))
