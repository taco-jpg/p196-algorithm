"""Build only the inert LengthTransport4 recovery manifest, workflow and source delta."""
from pathlib import Path
import ast,difflib,hashlib,json,re,shutil

ROOT=Path(__file__).resolve().parent
WORKSPACE=ROOT.parent
PACKET=ROOT/'packet'
BASE=WORKSPACE/'manager88_k1_loaded11_hosted_gate/repair-v2'
ACTUAL=WORKSPACE/'manager88-k1-window-retention/loaded11_run_51680732175'
PARENT='b7a57fd8ffb58cf1934c60f3f17b266e6a46d6dc'
TREE='de1fa55ea3cde377fc0b9a1deb3c9d84ca25cded'
DEST='research/checkpoints/serotine75-k1-pairsum-20261224/length4-recovery-gate'
MODULE='P196.K1WindowRetention.LengthTransport'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,value):p.write_bytes((json.dumps(value,indent=2,sort_keys=True)+'\n').encode())
def info(p):return {'bytes':p.stat().st_size,'sha256':sha(p)}

def main():
    old=json.loads((BASE/'packet/manifest.json').read_text())
    original=PACKET/'LengthTransportImportedAudit.lean.txt';executed=PACKET/'ImportedAudit.lean.txt'
    source=PACKET/'LengthTransport.lean.txt';contracts=json.loads((PACKET/'contracts.json').read_text())
    ends=[x['endpoint'] for x in contracts['entries']]
    assert sha(source)=='eaa69dfbbdfe9085bf2e6defbca82900ca777cb6305f31d9fdd5fe48cde144fa'
    assert sha(original)=='3630d54c2187988141bc4d2cccf7394ae20ae2f288f854d7dd384ef0f85e88a2'
    assert executed.read_bytes()==original.read_bytes()+b'\n'+''.join('#check @'+n+'\n' for n in ends).encode()
    provenance=PACKET/'provenance/root-loaded11';provenance.mkdir(exist_ok=True)
    for a,b in [(BASE/'packet/gate.py',provenance/'gate.py.txt'),
                (BASE/'packet/loaded_dependencies.py',provenance/'loaded_dependencies.py.txt'),
                (BASE/'workflow.yml.txt',provenance/'workflow.yml.txt')]:shutil.copyfile(a,b)
    held=PACKET/'provenance/held77'
    qualification=('Original Norm compilation omitted warningAsError. Its original replay and imported audits '
      'remain the historical evidence; no strict historical Norm compilation is claimed. The seven accepted '
      'source/object pairs, including repaired LoadedTables39803/object1e068 from run51680732175, are reused '
      'unchanged. Only LengthTransport is newly compiled and replayed.')
    recovery={'schema':'p196-length4-recovery-ownership-and-scope-v1',
      'source_author':88,'historical_held_control_author':77,'historical_verifier':77,'historical_fence':1,
      'current_verification_owner':88,'current_verification_fence':2,'owner_assignment_event':5045,
      'task':'p196-k1-lengthtransport4-exclusive-lean-verification',
      'held_checkpoint':'384e6d364584e058232d989fc21d41636560ba70',
      'mathematical_source_checkpoint':'ddc6c77fcec175b8dc3ca8c49c32a204e5c61c8c',
      'publication_parent':PARENT,'publication_parent_tree':TREE,
      'held_control_qualification':'The exact held77 controls remain historical and are never imported or executed. Their LoadedTables01221 pending status, fence1, branch77 and 4GiB/1200s policy are superseded only for this root-owned gate by genuine Loaded11 acceptance4806 and explicit owner88 fence2/event5045. The old hold flags are not flipped.',
      'historical_source_binding_qualification':'The original SOURCE_BINDING.json and old source-only reviews remain byte-preserved historical snapshots. They do not claim later native acceptance. This new gate preserves the original Length source and all four original complete audit contracts.',
      'accepted_loaded11':{'run_id':51680732175,'job_id':159755254187,'artifact_id':17806153052,
        'source_commit':'487a661c3d2cf2c0848ed63fdf033e71049622f2','accepted_serotine_event':4806,
        'permanent_publication_reference_supplied_by_manager':'7041','archive':info(ACTUAL/'original_artifact.zip')},
      'mathematical_scope':'Same-clock feasible equality for two initial Nat lengths with the required residue, using the SAME loaded table/growth/carry schedule. All original hypotheses remain. No complete physical numeral orbit equivalence, arbitrary-length crop room, real carry-table agreement, no-wrap discharge, decimal196 membership or C++ implementation claim.',
      'native_allocation':'Existing75 push route, attempt1 only, one strict target compile, official replay of that SAME object, full4 imported audit. Root88 alone publishes and activates.',
      'dependency_compilations':0,'dependency_replays':0,'checker_builds':0,'runtime_builds':0,
      'canonical_integration':False,'original_decimal_196_status':'UNDECIDED'}
    save(PACKET/'RECOVERY_CONTEXT.json',recovery)
    (PACKET/'README.md').write_text('''# LengthTransport4 recovery gate

Status: frozen source and inert controls for independent review. No LengthTransport native acceptance is claimed.

The only new target is `P196.K1WindowRetention.LengthTransport`. Its original 11855-byte source and 2540-byte full4 audit are unchanged. The executed audit appends exactly one LF and four `#check @` displays. The original contract ledger retains all 23 explicit outer arguments. The mathematical result concerns finite-window feasibility under the same table, growth and carry schedule with the stated length residue.

Manager88 owns verification fence2 under assignment5045. The exact held77 checkpoint384e6d364584e058232d989fc21d41636560ba70 is preserved as historical control work, with author credit. Those historical controls, hold flags, branch77, old pending Loaded source and old resource limits are never executed by this route. `RECOVERY_CONTEXT.json` states the supersession precisely. The correction receipt records the initial local extra-LF transport defect and restoration against every original Git blob.

The accepted Loaded11 run51680732175/artifact17806153052 supplies exactly seven unchanged source/object pairs: Norm, ClearBit, PairSum, Scans, Step, Horizon and LoadedTables. Its complete original 70-member ZIP, stage receipts, logs and bindings are retained by the future gate. The existing official runtime provider and binaries are reused unchanged. No old project object, compiler or checker is rebuilt or replayed. Original Norm's warningAsError qualification remains explicit.

The active controls use the same existing75 finite push route at attempt1, one CPU/thread, 2GiB and 30 seconds per stage. There are exactly three new native stages: strict compile, official same-object replay and the full4 imported type/axiom audit. Four complete type displays and four standard-axiom reports are required. Runtime and source/object hashes are checked before and after native stages. Every outcome retains actual receipts, logs, bindings, packet and workflow; failures cannot become acceptance.

Only root88 may publish and activate this packet. Metadata preflight performs no compiler/checker invocation, runtime hydration or network action. Canonical integration remains false and the original decimal196 conjecture remains UNDECIDED. Physical crop room, actual carry/table agreement, base10 instantiation, C++ integer/array execution and actual196 membership remain separate obligations.
''')
    expected=json.loads((PACKET/'prerequisite/LENGTH4_INDEPENDENT_EXPECTED_INPUTS.json').read_text())
    pairs=[]
    for x in expected['pairs']:
        m=x['module'];p=ACTUAL/'extracted'/x['source']['archive_member']
        pairs.append({'module':m,'source_sha256':x['source']['sha256'],'source_bytes':x['source']['bytes'],
          'object_sha256':x['object']['sha256'],'object_bytes':x['object']['bytes'],
          'imports':re.findall(r'(?m)^import\s+([\w.]+)\s*$',p.read_text())})
    c={'schema':'p196-r88-length4-recovery-gate-v1','repository':'taco-jpg/p196-algorithm',
      'branch':'research/serotine75-k1-pairsum-verify-20261224','packet_repository_path':DEST,
      'publication_parent':PARENT,'publication_parent_tree':TREE,
      'publication_status':'INACTIVE_REQUIRES_INDEPENDENT_CONTROL_REVIEW_AND_ROOT_ACTIVATION',
      'task_id':'p196-k1-lengthtransport4-exclusive-lean-verification','source_owner':88,
      'verification_owner':88,'verification_fence':2,'owner_assignment_event':5045,
      'held77_provenance':{'commit':recovery['held_checkpoint'],'historical_control_author':77,
        'controller_sha256':sha(held/'controller.py'),'manifest_sha256':sha(held/'manifest.json'),
        'original_source_checkpoint':recovery['mathematical_source_checkpoint'],
        'historical_controls_executed':False},
      'archives':{'runtime':old['archives']['runtime'],'loaded11':{'kind':'artifact','format':'zip',
        'artifact_id':17806153052,'run_id':51680732175,
        'source_commit':'487a661c3d2cf2c0848ed63fdf033e71049622f2',
        'sha256':'c478a0fe898a9820a013e33ab2d653db84be3c4cf846bb9e212b4ef578089924',
        'download_limit_bytes':33554432}},
      'runtime':old['runtime'],'expected_dependency_bindings':pairs,
      'target':{'module':MODULE,'source_path':source.name,**info(source),
        'imports':re.findall(r'(?m)^import\s+([\w.]+)\s*$',source.read_text())},
      'audit':{'source_path':original.name,'original_sha256':sha(original),'original_bytes':original.stat().st_size,
        'executed_source_path':executed.name,'executed_sha256':sha(executed),'executed_bytes':executed.stat().st_size,
        'expected_type_examples':4,'axiom_queries':4,'full_type_checks':4,'explicit_outer_arguments':23,
        'append_only_bytes':executed.stat().st_size-original.stat().st_size},
      'endpoints':ends,'native_flags':old['native_flags'],'policy':old['policy'],
      'whole_native_wall_seconds':120,'cleanup_grace_seconds':10,
      'native_stage_count':3,'planned_native_stages':old['planned_native_stages'],
      'dependency_compilations':0,'dependency_replays':0,'checker_builds':0,'runtime_builds':0,
      'historical_qualification':qualification,
      'predecessor':{**recovery['accepted_loaded11'],'terminal_status':'ACCEPTED_LOADED11_FULL11',
        'root_review_sha256':sha(PACKET/'prerequisite/loaded11/PARENT_REVIEW.json'),
        'independent_review_sha256':sha(PACKET/'prerequisite/loaded11/INDEPENDENT_ACTUAL_REVIEW.json')},
      'mathematical_acceptance':False,'canonical_integration':False,'original_decimal_196_status':'UNDECIDED'}
    c['controls']={p.name:sha(p) for p in sorted(PACKET.glob('*.py'))}
    c['input_files']={p.relative_to(PACKET).as_posix():sha(p) for p in sorted(PACKET.rglob('*'))
      if p.is_file() and p.relative_to(PACKET).as_posix() not in c['controls'] and p.name!='manifest.json'
      and '__pycache__' not in p.parts}
    # Historical held77/manifest.json is an input, not the active manifest.
    for p in sorted((PACKET/'provenance').rglob('manifest.json')):c['input_files'][p.relative_to(PACKET).as_posix()]=sha(p)
    save(PACKET/'manifest.json',c)
    workflow=(BASE/'workflow.yml.txt').read_text()
    workflow=workflow.replace('P196 Manager88 LoadedTables11 gate','P196 Manager88 LengthTransport4 recovery gate')
    workflow=workflow.replace('loaded11-gate','length4-recovery-gate').replace('one-loaded11-target','one-length4-target')
    workflow=workflow.replace('Compile LoadedTables, replay the same object and audit eleven complete contracts',
      'Compile LengthTransport, replay the same object and audit four complete contracts')
    workflow=workflow.replace('p196-r88-loaded11-','p196-r88-length4-')
    workflow=workflow.replace('PASSED_LOADED11_COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS','PASSED_LENGTH4_COMPILE_REPLAY_FULL_TYPES_AND_AXIOMS')
    workflow=workflow.replace('Retain six original pairs, the new object and every actual diagnostic',
      'Retain seven accepted pairs, the new object and every actual diagnostic')
    workflow=workflow.replace(sha(BASE/'packet/manifest.json'),sha(PACKET/'manifest.json'))
    (ROOT/'workflow.yml.txt').write_bytes(workflow.encode())
    deltas={}
    for oldname,newname in [('gate.py','gate.py'),('loaded_dependencies.py','length_dependencies.py')]:
        a=(BASE/'packet'/oldname).read_text().splitlines(keepends=True);b=(PACKET/newname).read_text().splitlines(keepends=True)
        patch=''.join(difflib.unified_diff(a,b,fromfile='accepted-loaded11/'+oldname,tofile='length4-recovery/'+newname))
        p=ROOT/(newname+'.diff');p.write_bytes(patch.encode());deltas[p.name]=info(p)
    delta={'schema':'p196-length4-source-and-control-delta-v1','source_changed':False,'original_audit_changed':False,
      'source':info(source),'original_audit':info(original),'executed_audit':info(executed),
      'executed_audit_append':'Exactly one LF followed by four #check @fully-qualified-endpoint lines, 305 bytes total.',
      'definitions_headers_assumptions_changed':False,'original_complete_contract_count':4,'outer_arguments':23,
      'held77_immutable_commit':recovery['held_checkpoint'],'held77_original_body_count':25,
      'historical_intake_correction':info(PACKET/'provenance/HELD77_INTAKE_CORRECTION.json'),
      'baseline':{'gate':info(BASE/'packet/gate.py'),'workflow':info(BASE/'workflow.yml.txt')},
      'unchanged_helpers':{p.name:info(p) for p in PACKET.glob('*.py') if p.name not in ['gate.py','length_dependencies.py']},
      'new_controls':{n:info(PACKET/n) for n in ['gate.py','length_dependencies.py','manifest.json']},
      'workflow':info(ROOT/'workflow.yml.txt'),'deltas':deltas,
      'adaptation':'Select seven actual accepted pairs from Loaded11 instead of six prior imports; target LengthTransport and full4 audit; explicit owner88/fence2; same root75 runtime/limits/retention and exactly three new stages. Add explicit existing75 push guard, before/after binary hashes, and four display inventory check. Historical held77 code remains inert.',
      'native_invocations':0,'remote_mutations':0,'runtime_hydrations':0}
    save(ROOT/'SOURCE_CONTROL_DELTA.json',delta)
    print(json.dumps({'gate':info(PACKET/'gate.py'),'dependencies':info(PACKET/'length_dependencies.py'),
      'manifest':info(PACKET/'manifest.json'),'workflow':info(ROOT/'workflow.yml.txt'),
      'control_count':len(c['controls']),'input_count':len(c['input_files'])},indent=2))

if __name__=='__main__':main()
