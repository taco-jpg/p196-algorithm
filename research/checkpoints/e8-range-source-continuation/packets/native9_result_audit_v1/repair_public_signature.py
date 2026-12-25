#!/usr/bin/env python3
"""Repair one source-shape assertion; never import or invoke the auditor."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import shutil

ROOT = Path('/workspace/library-files/.scratch-e8e69f9d0f3e-native/tooling/native9_result_audit_v1')
BEFORE = 'f39f964d5d3f5caffb45c6c12710591d5b8764d03d5ceed3a07672c1f0669c33'
OLD = "        assert f'theorem valid : ValidRange sourceCheck {start} {count}' in source\n"
NEW = "        assert re.search(rf'theorem valid\\s*:\\s*ValidRange NeutralNineCap\\.EightBulkDepthTwoProduction\\.sourceCheck {start} {count}\\s*:=', source)\n"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def jbytes(value):
    return (json.dumps(value,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()

def main():
    if not __debug__:
        raise RuntimeError('Optimized Python is unsupported')
    source = ROOT/'audit_original_result.py'
    original = source.read_bytes()
    assert sha(original)==BEFORE
    text=original.decode()
    assert text.count(OLD)==1 and NEW not in text
    amended=text.replace(OLD,NEW)
    assert amended.replace(NEW,OLD).encode()==original
    ast.parse(amended)
    baseline=(ROOT/'history/audit_original_result.native8.202048.py').read_bytes()
    inverse=json.loads((ROOT/'EXACT_INVERSE.json').read_bytes())
    inverse['edits'].append({'before':OLD,'after':NEW,'count':1})
    inverse['source_sha256']=sha(amended.encode())
    inverse['source_bytes']=len(amended.encode())
    reversed_text=amended
    for edit in reversed(inverse['edits']):
        assert reversed_text.count(edit['after'])==edit['count']
        reversed_text=reversed_text.replace(edit['after'],edit['before'])
    assert reversed_text.encode()==baseline
    def functions(value):
        return {node.name:ast.get_source_segment(value,node) for node in ast.parse(value).body if isinstance(node,ast.FunctionDef)}
    old_funcs,new_funcs=functions(baseline.decode()),functions(amended)
    assert all(old_funcs[name]==new_funcs[name] for name in inverse['unchanged_helpers'])
    saved=[p for p in ROOT.rglob('*') if p.is_file()]
    history=ROOT/'history/auditor_v1_f39'
    history.mkdir(exist_ok=False)
    for p in saved:
        target=history/p.relative_to(ROOT)
        target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb') as stream:
            stream.write(p.read_bytes())
    source.write_bytes(amended.encode())
    (ROOT/'EXACT_INVERSE.json').write_bytes(jbytes(inverse))
    diff=''.join(difflib.unified_diff(baseline.decode().splitlines(True),amended.splitlines(True),fromfile='native8/audit_original_result.py',tofile='native9/audit_original_result.py'))
    (ROOT/'native8_to_native9.diff').write_bytes(diff.encode())
    repair_diff=''.join(difflib.unified_diff(text.splitlines(True),amended.splitlines(True),fromfile='native9/draft_f39',tofile='native9/public_signature_repaired'))
    (ROOT/'PUBLIC_SIGNATURE_REPAIR.diff').write_bytes(repair_diff.encode())
    contract=json.loads((ROOT/'CONTRACT.json').read_bytes())
    contract['source_sha256']=sha(amended.encode())
    contract['source_bytes']=len(amended.encode())
    contract['changed_checks'].append('Exact multiline fully qualified public valid signature matches the frozen composite source ABI.')
    (ROOT/'CONTRACT.json').write_bytes(jbytes(contract))
    record={'schema':'e8-native9-auditor-public-signature-source-repair-v1',
        'status':'SOURCE_ONLY_AST_AND_INVERSE_PASS_AUDITOR_NOT_RUN',
        'before_sha256':BEFORE,'after_sha256':sha(amended.encode()),'after_bytes':len(amended.encode()),
        'exact_single_replacement':{'before':OLD,'after':NEW},
        'inverse_to_draft_byte_exact':True,'inverse_to_native8_byte_exact':True,
        'unchanged_helpers':inverse['unchanged_helpers'],
        'reason':'Original composite leaves use a multiline fully qualified ValidRange statement. The earlier short-name single-line assertion would reject their exact bytes.',
        'auditor_invocations':0,'compiler_checker_intake_predicate_graph_or_download_invoked':False}
    (ROOT/'PUBLIC_SIGNATURE_REPAIR.json').write_bytes(jbytes(record))
    files=[]
    for p in sorted(ROOT.rglob('*')):
        if p.is_file() and p!=ROOT/'SOURCE_PACKET.json':
            raw=p.read_bytes();files.append({'path':str(p.relative_to(ROOT)),'bytes':len(raw),'sha256':sha(raw)})
    packet={'schema':'e8-native9-result-auditor-source-packet-v2','status':'SOURCE_PREPARED_NOT_RUN',
        'source_sha256':sha(amended.encode()),'expected_bindings_sha256':sha((ROOT/'EXPECTED_BINDINGS.json').read_bytes()),
        'files':files,'auditor_invocations':0,'repair_record_sha256':sha((ROOT/'PUBLIC_SIGNATURE_REPAIR.json').read_bytes())}
    (ROOT/'SOURCE_PACKET.json').write_bytes(jbytes(packet))
    print(json.dumps({'status':record['status'],'source_sha256':record['after_sha256'],'source_bytes':record['after_bytes'],
        'source_packet_sha256':sha((ROOT/'SOURCE_PACKET.json').read_bytes()),'repair_sha256':sha((ROOT/'PUBLIC_SIGNATURE_REPAIR.json').read_bytes())}))

if __name__=='__main__':
    main()
