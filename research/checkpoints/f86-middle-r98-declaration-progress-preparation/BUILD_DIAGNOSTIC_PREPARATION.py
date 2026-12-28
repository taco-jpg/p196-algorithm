import hashlib,json,pathlib,re,shutil
B=pathlib.Path(__file__).parent;P=B/'packet';P.mkdir(exist_ok=True)
E=pathlib.Path('/workspace/scratch/root64-six-r98-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-native')
NAME='OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport'
S=E/'lean/P196/Actual196NongrowthAdjacency'/f'{NAME}.lean';A=E/'lean/Audits'/f'{NAME}.lean'
def fp(s):
 if isinstance(s,str):s=s.encode()
 return {'bytes':len(s),'sha256':hashlib.sha256(s).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(s)).encode()+b'\0'+s).hexdigest(),'mode':'100644'}
def put(name,o):
 p=P/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(o,ensure_ascii=False,indent=2)+'\n' if not isinstance(o,str) else o);return fp(p.read_bytes())
original=S.read_text();audit=A.read_text();assert fp(original)['sha256']=='dd0b6376fce76c036a028390a22867b9ffe6a7cafb9aa52654ced801ac987b20'
matches=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)',original));assert len(matches)==49 and '#eval' not in original
def command(line):
 return '#eval do\n  let handle ← IO.FS.Handle.mk "/dev/stdout" .append\n  handle.putStr "'+line+'\\n"\n  handle.flush\n\n'
ops=[]
for i,m in enumerate(matches,1):
 line=f'P196_MIDDLE_DECLARATION_PROGRESS BEGIN {i:02d} {m.group(1)}'
 ops.append({'index':i,'declaration':m.group(1),'offset':m.start(),'inserted':command(line),'physical_line':line+'\n'})
end=original.index('\n#print axioms ',matches[-1].start())+1
ops.append({'index':50,'declaration':None,'offset':end,'inserted':command('P196_MIDDLE_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49'),'physical_line':'P196_MIDDLE_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49\n'})
current=original
for o in reversed(ops):current=current[:o['offset']]+o['inserted']+current[o['offset']:]
inverse=current
for o in ops:
 assert inverse.count(o['inserted'])==1
 inverse=inverse.replace(o['inserted'],'',1)
assert inverse==original
newmatches=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)',current));assert [m.group(1) for m in newmatches]==[m.group(1) for m in matches]
bindings=[]
for i,m in enumerate(matches):
 stop=matches[i+1].start() if i+1<len(matches) else end
 oldspan=original[m.start():stop];newstart=newmatches[i].start();newstop=current.index(ops[i+1]['inserted'],newstart) if i+1<len(matches) else current.index(ops[-1]['inserted'],newstart)
 newsp=current[newstart:newstop];assert newsp==oldspan
 bindings.append({'index':i+1,'name':m.group(1),'before':fp(oldspan),'after':fp(newsp),'full_declaration_and_separator_bytes_unchanged':True})
sourcepin=put('draft/'+NAME+'.lean.txt',current);auditpin=put('draft/FullTypeAudit.lean.txt',audit)
put('history/R98_FAILED_SOURCE.lean.txt',original);put('history/R98_FAILED_RUN.json',(E/'evidence/run.json').read_text());put('history/R98_COMPILE.log',(E/'evidence'/f'{NAME}.compile.log').read_text())
probe=original.split('\n',1)[0]+'\n\n'+command('P196_MIDDLE_IMPORT_PROBE IMPORTS_COMPLETE')
probepin=put('probe/ExactMiddleImportProbe.lean',probe)
put('INSTRUMENTATION_DELTA.json',{'schema':1,'status':'EXACT_PRINT_FLUSH_INSERTIONS_ONLY','baseline_source':{'custody_commit':'879947394237d44ce884b52fbab95eaa5b18892e','source_candidate':'fd85cae74af3213bac48facd8d774a18b9191a06','source_review':'94063a84f6564f7b8c3f5fead6376d9707c04f81',**fp(original)},'current_source':sourcepin,'operations':ops,'forward_then_inverse_exact':True,'original_49_declarations':49,'all_original_declaration_bytes_unchanged':True,'public_statement_and_proof_unchanged':True,'entire_public_suffix_including_markers_unchanged':False,'literal_audit_unchanged':True,'original_source_status':'Full consumer failed with OOM; prior isolated scalar success does not identify the current hotspot.'})
put('DECLARATION_BINDINGS.json',{'schema':1,'count':49,'rows':bindings,'boundary':'Each declaration keyword through the separator immediately before the next declaration; final declaration through the LF preceding #print axioms. Markers lie outside each exact original span.'})
put('EXPECTED_PROGRESS_LINES.json',{'schema':1,'ordered_lines':[o['physical_line'] for o in ops],'count':50,'interpretation':'BEGIN n means declaration n is about to elaborate. Seeing n and not n+1 identifies the active declaration only; it does not identify a tactic, prove acceptance of earlier declarations, or admit an endpoint. The final marker only means elaboration progressed beyond all declarations.'})
put('LOGGING_REQUIREMENTS.json',{'schema':1,'physical_stdout':'The native logger must create a previously absent nonsymlink regular file with append semantics; O_EXCL/O_NOFOLLOW and O_APPEND are required, not a post-hoc replacement.','child_FD1':['assert fstat(1) is regular','assert fcntl(F_GETFL)&O_APPEND before exec'],'marker_write':'IO.FS.Handle.mk /dev/stdout .append; exact fixed newline; Handle.flush. This bypasses #eval captured IO streams.','review_requirement':'Current R98 native logging is not claimed to satisfy this diagnostic contract. Root must review the distinct diagnostic wrapper/route before any execution.','output_hashes':'Hash and preserve exact original output bytes. Never strip arbitrary output or reconstruct missing log output.','acceptance':'Diagnostic output and any generated object are not native admission evidence.'})
cache=json.loads((B/'EXISTING_IMPORT_CACHE_ASSESSMENT.json').read_text());put('EXISTING_IMPORT_CACHE_ASSESSMENT.json',cache)
put('SOURCE_SCOPE.json',{'schema':1,'status':'SOURCE_ONLY_DIAGNOSTIC_PREPARATION_BLOCKED_PENDING_ROOT_REVIEW_AND_DISTINCT_AUTHORITY','source':sourcepin,'audit':auditpin,'exact_import_probe':probepin,'original_binders':17,'original_premises':14,'original_conclusion_implications':5,'additional_public_premises':0,'unchanged_declared_definitions_and_theorems':49,'markers':50,'hotspot':None,'actual_failure':{'custody':'879947394237d44ce884b52fbab95eaa5b18892e','run':52205806824,'job':161437915835,'head':'eb40bc5c72ad3c1cac889a08aad61c91279681c3','seconds':277.175651693,'returncode':1,'diagnostic':'INTERNAL PANIC: out of memory','new_objects':0,'original_ledger':'ART1 LOG0 decoder0 verifier0 CLOSED; never retry or reacquire R98'},'local_cache':{'accepted_object_matches':63,'all_declared_standard_olean_matches':1471,'compiler_checker_Lean_libraries_matches':5,'full5145_runtime_restored':False},'proposed_execution_separation':{'exact_import_probe':{'source':'probe/ExactMiddleImportProbe.lean','purpose':'If independently authorized, load the exact same Fourteen supplier with all63 accepted project objects and print one physical ready marker. It is not a full consumer run.','cpu_seconds':60,'wall_seconds':60,'address_space_bytes':8589934592,'cpu_count':1,'stack_bytes':67108864,'new_olean_output':None},'full_declaration_progress':{'purpose':'Only after distinct Root-reviewed authority; instrumented original Middle source, no proof change.','cpu_seconds':1200,'wall_seconds':1200,'address_space_bytes':8589934592,'cpu_count':1,'stack_bytes':67108864,'all_existing_native_limits_preserved':True}},'actual_distinct_task':None,'branch':None,'run':None,'native_acceptance':False,'new_object':None,'current_ledger':{'ART':0,'LOG':0,'decoder':0,'verifier':0,'native':0,'local_lean':0},'P196':'UNDECIDED'})
put('PREPARATION_DATA_CHECKS.json',{'schema':1,'status':'PASS_SOURCE_INVERSE_AND_LOCAL_CACHE_DATA_ONLY','checks':[{'name':'exact-original-source','pass':True},{'name':'49-declarations','pass':True},{'name':'50-unique-physical-markers','pass':True},{'name':'entire-forward-inverse','pass':inverse==original},{'name':'all49-complete-spans-exact','pass':all(x['full_declaration_and_separator_bytes_unchanged'] for x in bindings)},{'name':'literal-audit-exact','pass':fp(audit)==auditpin},{'name':'all63-local-accepted-objects','pass':cache['summary']['accepted_matches']==63},{'name':'all1471-standard-oleans','pass':cache['summary']['standard_olean_matches']==1471},{'name':'five-runtime-components','pass':cache['summary']['runtime_component_matches']==5}], 'failed':0,'lean_or_native_execution':0})
put('README.md','# Middle declaration progress diagnostic preparation\n\nThe saved R98 compile failed with OOM after277.175651693 seconds and did not identify a declaration. This packet changes no proof or theorem statement. It adds50 fixed physical print/flush commands around49 unchanged declarations; the complete inverse restores the exact failed source, including the earlier scalar repair. The literal audit is unchanged.\n\nA read-only cache check found all63 exact admitted project objects, all1471 declared toolchain .olean files and five compiler/checker/Lean-library identities. This does not restore or authenticate the complete5145-entry runtime. No binary was executed.\n\nA separate exact-import probe is provided for Root review. Both the probe and full declaration-progress execution remain blocked until distinct reviewed authority. The full diagnostic retains1200-second native limits; the standalone import-only proposal is narrower60 seconds. Root owns all execution and original intake. No R98 retry, provider request, branch or gate change is authorized here.\n')
shutil.copyfile(__file__,P/'BUILD_DIAGNOSTIC_PREPARATION.py');shutil.copyfile(B/'INSPECT_EXISTING_IMPORT_CACHE.py',P/'INSPECT_EXISTING_IMPORT_CACHE.py')
rows=[{'path':str(f.relative_to(P)),**fp(f.read_bytes()),'characters':len(f.read_text())} for f in sorted(P.rglob('*')) if f.is_file()]
(B/'PACKET_ROWS.json').write_text(json.dumps(rows,indent=2)+'\n')
print(json.dumps({'files':len(rows),'source':sourcepin,'audit':auditpin,'probe':probepin,'bytes':sum(x['bytes'] for x in rows)},ensure_ascii=False))
