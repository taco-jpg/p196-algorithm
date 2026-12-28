import base64, gzip, hashlib, json, pathlib, shutil

here = pathlib.Path(__file__).resolve().parent
packet = here / 'packet'
packet.mkdir(exist_ok=True)
root = pathlib.Path('/workspace/scratch')
component = root / 'root64-middle-predecessor-repair106/packet/component'
full = root / 'root64-middle-predecessor-full106/packet'
failed = root / 'root64-refined-three-scalars-full121/target_01'
peer = root / 'cap-middle-private36-independent-0001'

def fp(b):
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'mode': '100644'}

def read(path):
    return path.read_bytes()

def save(name, data):
    path = packet / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)

def decl(text):
    i = text.index('private theorem middle_predecessor_scalar')
    candidates = [x for x in (text.find('\nprivate ', i + 1), text.find('\ntheorem ', i + 1)) if x >= 0]
    raw = text[i:min(candidates)]
    return raw.rstrip('\n') + '\n'

checks = []
def check(name, condition):
    checks.append({'name': name, 'passed': bool(condition)})
    assert condition, name

paths = {
    'failed/FULL_SOURCE.lean.txt': failed / 'P196/Actual196NongrowthAdjacency/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethElevenTwelveRefined.lean',
    'failed/FullTypeAudit.lean': failed / 'FullTypeAudit.lean',
    'failed/RUN.json': failed / 'RUN.json',
    'failed/compile.log': failed / 'compile.log',
    'supplier/FULL_MIDDLE_SOURCE.lean.txt': full / 'source/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean',
    'supplier/FULL_LOCAL_RESULT.json': full / 'FULL_LOCAL_RESULT.json',
    'supplier/ROOT_SOURCE_ADMISSION.json': full / 'ROOT_SOURCE_ADMISSION.json',
    'supplier/INDEPENDENT_SOURCE_REVIEW.json': peer / 'publication/INDEPENDENT_SOURCE_REVIEW.json',
    'supplier/INDEPENDENT_SOURCE_READBACK.json': peer / 'readback/SOURCE_READBACK.json',
    'supplier/PUBLICATION_IDENTITIES.json': peer / 'PUBLICATION_IDENTITIES.json',
}
for name in ['MiddlePredecessorScalarIsolated.lean', 'MiddlePredecessorScalarIsolatedAudit.lean',
             'LEAN_VERIFICATION.json', 'compile.log', 'official_replay.log', 'imported_audit.log',
             'compile.resource.json', 'official_replay.resource.json', 'imported_audit.resource.json',
             'REPAIRED_DECLARATION.lean.txt', 'OBJECT_ENCODING.json', 'MiddlePredecessorScalarIsolated.olean.gz.base64.txt']:
    paths['supplier/component/' + name] = component / name
for name in ['REPLACEMENT_BLOCK.lean.txt', 'FAILED_BLOCK.lean.txt', 'EARLY_EQUIVALENCE.json', 'REMOTE_SUPPLIER_READS.json']:
    paths[name] = here / name
for name, path in paths.items():
    save(name, read(path))

files = {name: read(packet / name) for name in paths}
current = files['failed/FULL_SOURCE.lean.txt'].decode()
supplier = files['supplier/FULL_MIDDLE_SOURCE.lean.txt'].decode()
isolated = files['supplier/component/MiddlePredecessorScalarIsolated.lean'].decode()
old_block = decl(current)
replacement = decl(supplier)
check('current failed body equals immutable 120 body', old_block == decl((root / 'root64-refined-rows-scalar120/packet/FULL_SOURCE_REPAIRED.lean.txt').read_text()))
check('entire failed current source equals immutable 120 source', current == (root / 'root64-refined-rows-scalar120/packet/FULL_SOURCE_REPAIRED.lean.txt').read_text())
check('all parameter names, types, hypotheses and conclusion are byte-identical', old_block.split(' := by')[0] == replacement.split(' := by')[0])
check('replacement is the entire accepted Middle106 private proof', replacement == files['REPLACEMENT_BLOCK.lean.txt'].decode())
check('replacement is the entire checked isolated private proof', replacement == decl(isolated))
raw_supplier = files['supplier/component/REPAIRED_DECLARATION.lean.txt']
check('supplier raw declaration differs only by three terminal LF separators', raw_supplier == replacement.encode() + b'\n\n\n')
check('failed replacement preimage exact', old_block.encode() == files['FAILED_BLOCK.lean.txt'])
check('replacement unique in supplier source', supplier.count(replacement) == 1)
check('failed block unique in current source', current.count(old_block) == 1)
after = current.replace(old_block, replacement, 1)
check('exact whole-source inverse', after.replace(replacement, old_block, 1) == current)
check('current source prefix preserved', after.split(replacement)[0] == current.split(old_block)[0])
check('entire source suffix including public proof preserved', after.split(replacement)[1] == current.split(old_block)[1])
check('replacement contains no sorry/admit/new axiom', not any(x in replacement for x in ['sorry', 'admit', 'axiom ', 'unsafe', 'native_decide']))
check('six parameters retained', '(a z delta back low y : Nat)' in replacement)
check('five exact hypothesis names retained', all('(' + x + ' :' in replacement for x in ['hDelta','hLow','hBackEq','hBalance','hy']))
check('four exact conclusion conjuncts retained', 'a = 9 ∧ low = 1 ∧ delta = 0 ∧ 9 ≤ y := by' in replacement)

run = json.loads(files['failed/RUN.json'])
check('failed source receipt matches full bytes', fp(files['failed/FULL_SOURCE.lean.txt']) == run['source'])
check('failed audit receipt matches full bytes', fp(files['failed/FullTypeAudit.lean']) == run['audit'])
check('observed first error is exact scalar first omega', ':1012:24: error: omega' in files['failed/compile.log'].decode())
check('failed run has only one compile stage', len(run['stages']) == 1 and run['stages'][0]['stage'] == 'compile')
check('current run is failed, not newly accepted', run['status'] == 'FAILED_COMPILE' and run['stages'][0]['returncode'] != 0)

receipt = json.loads(files['supplier/component/LEAN_VERIFICATION.json'])
check('isolated source identity', fp(files['supplier/component/MiddlePredecessorScalarIsolated.lean']) == receipt['source'])
check('isolated literal audit identity', fp(files['supplier/component/MiddlePredecessorScalarIsolatedAudit.lean']) == receipt['audit'])
check('isolated complete three-stage success', receipt['status'] == 'PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT' and [s['stage'] for s in receipt['stages']] == ['compile','official_replay','imported_audit'])
for stage in receipt['stages']:
    label = stage['stage']
    check(label + ' saved success', stage['returncode'] == 0 and stage['timed_out'] is False)
    check(label + ' saved complete log identity', fp(files['supplier/component/' + stage['log']])['sha256'] == stage['log_sha256'])
    check(label + ' exact physical resource receipt', fp(files['supplier/component/' + stage['resource_receipt_file']]) == stage['resource_receipt'])
    check(label + ' exact same object identity', stage['object'] == receipt['object'])
check('isolated standard two axioms', sorted(receipt['axioms']) == ['Quot.sound','propext'])
check('historical postprocessor correction is explicit without replay', receipt['postprocessor_qualification']['stages_repeated'] == 0)
encoding = json.loads(files['supplier/component/OBJECT_ENCODING.json'])
encoded = files['supplier/component/MiddlePredecessorScalarIsolated.olean.gz.base64.txt']
check('whole saved scalar carrier identity', fp(encoded) == encoding['base64_text'])
gz = base64.b64decode(encoded.strip(), validate=True)
check('whole scalar gzip identity', fp(gz) == encoding['gzip'])
raw = gzip.decompress(gz)
check('whole scalar object recovered identity', fp(raw) == encoding['object'] == receipt['object'])
check('saved local scalar object identical', read(root / 'root64-middle-predecessor-repair106/MiddlePredecessorScalarIsolated.olean') == raw)
full_receipt = json.loads(files['supplier/FULL_LOCAL_RESULT.json'])
check('accepted full Middle source exact', fp(files['supplier/FULL_MIDDLE_SOURCE.lean.txt']) == full_receipt['source'])
check('saved full Middle three stages pass', full_receipt['status'] == 'PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT' and len(full_receipt['stages']) == 3 and all(s['returncode'] == 0 and not s['timed_out'] for s in full_receipt['stages']))
check('full Middle same object across three stages', all(s['object'] == full_receipt['object'] for s in full_receipt['stages']))
full_object = pathlib.Path(full_receipt['stages'][0]['command'][7])
if not full_object.exists():
    command = full_receipt['stages'][0]['command']; full_object = pathlib.Path(command[command.index('-o')+1])
check('full Middle existing local object identity', fp(read(full_object)) == full_receipt['object'])
identities = json.loads(files['supplier/PUBLICATION_IDENTITIES.json'])
review = json.loads(files['supplier/INDEPENDENT_SOURCE_REVIEW.json'])
check('prior genuine source review body authenticated', fp(files['supplier/INDEPENDENT_SOURCE_REVIEW.json']) == identities['main'])
check('prior genuine source review exact candidate', review['candidate']['commit'] == 'a1b4520def8d5fda1e018c59f448c9f374bfa22a')
check('prior genuine source review exact source', all(review['source'][k] == full_receipt['source'][k] for k in full_receipt['source']))
check('prior full 17/14/five retained in supplier', [full_receipt[k] for k in ['original_binders','original_premises','conclusion_implications','new_public_premises']] == [17,14,5,0])
remote = json.loads(files['REMOTE_SUPPLIER_READS.json'])
mapping = {'component/MiddlePredecessorScalarIsolated.lean':'supplier/component/MiddlePredecessorScalarIsolated.lean', 'component/LEAN_VERIFICATION.json':'supplier/component/LEAN_VERIFICATION.json', 'component/REPAIRED_DECLARATION.lean.txt':'supplier/component/REPAIRED_DECLARATION.lean.txt', 'draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport.lean.txt':'supplier/FULL_MIDDLE_SOURCE.lean.txt'}
for row in remote['whole_reads']:
    check('fresh whole immutable supplier read ' + row['path'], fp(files[mapping[row['path']]]) == {k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']})

report = {'schema':1,'status':'PASS_EXACT_PREVIOUSLY_CHECKED_SCALAR_BODY_REUSE','checks':checks,'passed':len(checks),'failed':0,'new_Lean_processes':0,'historical_suites_rerun':0}
save('DATA_REPORT.json', (json.dumps(report,indent=2)+'\n').encode())
delta = {'schema':1,'operation_count':1,'before':old_block,'after':replacement,'before_binding':fp(old_block.encode()),'after_binding':fp(replacement.encode()),'source_before':fp(current.encode()),'source_after_if_integrated_alone':fp(after.encode()),'inverse_exact':True,'public_type_changed':False,'public_proof_changed':False,'imports_changed':False,'shared_sources_written':False,'separator_qualification':'Declaration comparison retains one terminal LF. The exact old supplier declaration file contains three additional terminal LF separator bytes; no proof character is normalized.'}
save('EXACT_REUSE_DELTA.json',(json.dumps(delta,indent=2)+'\n').encode())
main = {'schema':1,'status':'PASS_EXACT_PREVIOUSLY_CHECKED_SCALAR_BODY_REUSE','review_scope':'The single middle_predecessor_scalar replacement only. No review of future22_exclusions, no current full Refined acceptance, no new mathematical hypothesis.','current_failed_source':run['source'],'current_failed_run':{'status':run['status'],'stage_count':len(run['stages']),'compile_returncode':run['stages'][0]['returncode'],'seconds':run['stages'][0]['seconds'],'qualification':'The saved log exposes the scalar error and separate errors outside this review. Returncode is recorded as observed; no inferred cause of process termination.'},'replacement':fp(replacement.encode()),'full_interface_unchanged':True,'parameter_count':6,'hypothesis_count':5,'conclusion_conjuncts':4,'supplier':{'candidate':review['candidate'],'source':full_receipt['source'],'genuine_review':identities['review'],'genuine_readback':identities['readback'],'isolated_source':receipt['source'],'isolated_audit':receipt['audit'],'isolated_object':receipt['object'],'isolated_stage_results':[{'stage':s['stage'],'returncode':s['returncode'],'seconds':s['seconds']} for s in receipt['stages']],'isolated_axioms':receipt['axioms'],'full_Middle_object':full_receipt['object'],'full_Middle_stage_results':[{'stage':s['stage'],'returncode':s['returncode'],'seconds':s['seconds']} for s in full_receipt['stages']]},'checks':{'passed':len(checks),'failed':0,'report':fp(read(packet/'DATA_REPORT.json'))},'proof_review':['low=1 follows from the nonnegative balance and low<=1.','The balance then gives a+back=9. If back is positive, a<=8 and delta<=1 force (a+delta)/10=0, contradicting the back equation.','Thus back=0 and a=9. A positive delta would be1, forcing quotient1 and contradicting back=0.','Substitution into the original emission equation gives y=(z+1)%10+9 and therefore y>=9.'],'qualifications':['This is exact reuse of an already checked private declaration and its literal public isolated export. No previous Lean process, scalar enumeration or historical DATA suite is rerun.','The prior isolated failed attempt and later output-line-wrapping postprocessor correction remain immutable in the supplier candidate; successful source/object/stages did not change.','The exact failed current source and log are retained. Only a replacement block and inverse are prepared; Root owns full integration and execution.','Current full original196 Refined acceptance remains false. P196 remains UNDECIDED.'], 'new_Lean_processes':0,'native_or_original_provider_calls':0,'current_full_Refined_accepted':False,'P196':'UNDECIDED'}
save('INDEPENDENT_SCALAR_REUSE_REVIEW.json',(json.dumps(main,indent=2)+'\n').encode())
save('SEAL_SCALAR_REUSE.py',read(pathlib.Path(__file__)))
manifest={str(f.relative_to(packet)):fp(read(f)) for f in sorted(packet.rglob('*')) if f.is_file()}
(here/'PACKET_MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
(here/'PUBLICATION_PAYLOAD.json').write_text(json.dumps({'files':{n:(packet/n).read_text() for n in manifest},'manifest':manifest},ensure_ascii=True))
print(json.dumps({'checks':len(checks),'main':fp(read(packet/'INDEPENDENT_SCALAR_REUSE_REVIEW.json')),'files':len(manifest),'payload_bytes':(here/'PUBLICATION_PAYLOAD.json').stat().st_size,'replacement':fp(replacement.encode())}))
