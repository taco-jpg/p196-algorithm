"""Independent static review of new 2/19 evidence binding. No guard execution."""
from pathlib import Path
import ast, hashlib, json, re

R=Path('/workspace/scratch/41adaf5a294f')
B=R/'inactive_tail_canonicalization/native_binding'
OLD=R/'anchored_reachable_constructor/native_binding'

def digest(b):return hashlib.sha256(b).hexdigest()
def read(p):return json.loads(p.read_bytes())
def frozen(p,h):
    b=p.read_bytes();assert digest(b)==h,str(p);return b
def ast_functions(s):
    return {n.name:ast.dump(n,include_attributes=False) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def forward(original,changes):
    text=original
    for row in changes:
        i=row['offset'];old=row['old'];new=row['new']
        assert text[i:i+len(old)]==old,(i,old[:40])
        text=text[:i]+new+text[i+len(old):]
    return text

def main():
    target=B/'independent_source_review.json'
    assert not target.exists(),'This exact static review is already complete'
    oldguard=frozen(OLD/'source/dfa196_search/reachable_cutoff_gate.py','dcd7e774ac14731f1b8346685cce5d78a0268959652bb89d104ff2fb82e3a325')
    guard=frozen(B/'source/dfa196_search/inactive_tail_gate.py','3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4')
    pinraw=frozen(B/'inactive_tail_pin.json','e8b92694b74b3c6c19f2305ae8288c6b2461ea77437a357703d4f2f5a0776ac9')
    manifest=read(B/'binding_manifest.json')
    assert digest((B/'binding_manifest.json').read_bytes())=='cacc4277ff8ac046f2536191a3185a918d263705c06327f1810d01862ede9aa5'
    changes=read(B/'source_derivation.json')
    oldbody=frozen(OLD/'gate_body.py.inc',changes['parent_body_sha256']).decode()
    body=frozen(B/'gate_body.py.inc',changes['body_sha256']).decode()
    oldbuilder=frozen(B/'history/accepted_reachable_cutoff_builder.py.txt',changes['parent_builder_sha256']).decode()
    builder=frozen(B/'prepare_binding.py',changes['builder_sha256']).decode()
    assert len(changes['body_edits'])==19 and len(changes['builder_edits'])==28
    assert forward(oldbody,changes['body_edits'])==body
    assert forward(oldbuilder,changes['builder_edits'])==builder
    assert guard.decode()[guard.decode().index('def need('):]==body
    oldf,newf=ast_functions(oldguard),ast_functions(guard)
    unchanged=['need','digest','_path','_raw','_json','_audit','_write_new','_file_map','_copy_path','_fixed','_closure','copy_gate_receipts','check_run_gate']
    for name in unchanged:assert oldf[name]==newf[name],name
    imports=[ast.unparse(n) for n in ast.parse(guard).body if isinstance(n,(ast.Import,ast.ImportFrom))]
    assert imports==['from pathlib import Path, PurePosixPath','import hashlib, json, os, re']
    for n in ast.walk(ast.parse(guard)):
        if isinstance(n,ast.Call) and isinstance(n.func,ast.Name):assert n.func.id not in {'eval','exec','compile','__import__'}
    pin=json.loads(pinraw)
    assert pin['module_count']==2 and pin['endpoint_count']==19 and pin['status']=='FULL_KERNEL_PASS'
    entries={}
    def collect(obj):
        if isinstance(obj,dict):
            if {'path','bytes','sha256'}<=set(obj):
                p=obj['path'];assert not p.startswith('/') and '..' not in Path(p).parts
                row={'bytes':obj['bytes'],'sha256':obj['sha256']}
                assert p not in entries or entries[p]==row
                entries[p]=row
            else:
                for v in obj.values():collect(v)
        elif isinstance(obj,list):
            for v in obj:collect(v)
    collect(pin)
    assert entries==manifest['source_files'] and len(entries)==38
    for p,row in entries.items():
        raw=(B/'source'/p).read_bytes()
        assert len(raw)==row['bytes'] and digest(raw)==row['sha256'],p
    groups={'inactive_tail':('InactiveTail',14,50,482,'f490018cad21be841f4dec3f3247c93e1f191073d840bb992f884d8332bd79b0'),
            'native_witness':('InactiveTailNativeWitness',5,66,627,'177d67d95525e0fdd38e277a21019f57ee9b965e0d55fc333c56878478516a38')}
    reports={};closures={}
    for name,(short,endpoints,imports_count,protected_count,reportsha) in groups.items():
        reportpath=B/'source'/pin['reports'][name]['path']
        report=json.loads(frozen(reportpath,reportsha));reports[name]=report
        assert report['status']=='PASS' and report['module_count']==report['fresh_kernel_replays']==1
        assert report['fresh_endpoint_audits']==endpoints and report['incomplete_modules']==0
        assert report['accepted_dependency_modules']==imports_count
        assert report['accepted_dependency_compiles']==report['accepted_dependency_replays']==0
        assert report['full_native_cnf_equivalence_claimed'] is False and report['all_time_196_claim'] is False
        assert len(report['protected_inputs'])==protected_count
        assert report['all_raw_Word_language_equivalence'] is False
        plan=read(B/'source'/pin['plans'][name]['path'])
        proof=pin['proofs'][short]
        official=read(B/'source'/proof['official_receipt']['path'])
        invocation=read(B/'source'/proof['invocation_receipt']['path'])
        closure=plan['closures'][short];closures[short]=closure
        assert official['status']=='PASS' and official['before']==official['after']==closure
        assert [r['returncode'] for r in official['steps']]==[0,0]
        assert invocation['status']=='PASS' and invocation['protected_before']==invocation['protected_after']==report['protected_inputs']
        assert invocation['ordered_axiom_audit']==report['modules'][0]['ordered_axiom_audit']
        assert official['endpoints']==proof['endpoints'] and len(proof['endpoints'])==endpoints
        for axs in invocation['ordered_axiom_audit'].values():assert set(axs)<={'propext','Classical.choice','Quot.sound'}
        expected={m:x for m,x in closure.items() if m!=proof['module']}
        assert expected==plan['accepted_module_pins']==report['accepted_module_pins']
        source=(B/'source'/proof['source']['path']).read_text()
        assert not re.search(r'\b(sorry|admit|axiom)\b',source)
    assert sorted(map(len,closures.values()))==[51,67]
    assert len(set().union(*(set(x) for x in closures.values())))==67
    restored=read(B/'source'/pin['restoration']['path'])
    pairs={m:{} for m in restored['modules']}
    for row in restored['protected_files']:pairs[row['module']][row['kind']]=row['sha256']
    early=dict(reports['inactive_tail']['accepted_module_pins'])
    p=pin['proofs']['InactiveTail'];early[p['module']]={'source':p['source']['sha256'],'object':p['object']['sha256']}
    assert len(early)==51 and len(pairs)==15 and not set(early).intersection(pairs)
    assert {**early,**pairs}==reports['native_witness']['accepted_module_pins']
    report={
        'schema':'p196-inactive-tail-native-binding-independent-source-review-v1',
        'status':'PASS_SOURCE_AND_ACTUAL_EVIDENCE_READY_FOR_FIRST_METADATA_BINDING',
        'reviewer':'/root','pin_sha256':digest(pinraw),'guard_sha256':digest(guard),
        'manifest_sha256':digest((B/'binding_manifest.json').read_bytes()),
        'source_derivation_sha256':digest((B/'source_derivation.json').read_bytes()),
        'actual_groups':{'inactive_tail':[1,14],'native_witness':[1,5]},
        'closure_sizes':[51,67],'closure_union':67,'protected_files':[482,627],
        'source_files':38,'exact_body_edits':19,'exact_builder_edits':28,
        'unchanged_path_hash_audit_copy_functions':unchanged,
        'findings':[
            'Every pinned byte is actual completed evidence; two primary reports retain separate semantic scopes.',
            'The new inventory and15-restoration checks bind the exact51+15 imported source/object union.',
            'Every accepted import identity is checked against both the original plan and primary report.',
            'The native witness requires ReachableNormal and existing original witnesses; the prior reachable4/10 binding remains independently required by the constructor.',
            'No universal raw-word equivalence, concrete numeric-CNF equivalence, invariant existence or decimal196 conclusion is inferred.',
            'The copied-proof guard is a metadata consumer; no compiler, kernel checker or solver is launched.'],
        'guard_calls':0,'proof_calls':0,'controls':0,'solver_calls':0,
        'approved_next_action':'One first metadata check/copy/readback of these exact38 inputs, with no old gate execution.'}
    target.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({'status':report['status'],'sha256':digest(target.read_bytes()),'files':38,'proof_calls':0}))

if __name__=='__main__':main()
