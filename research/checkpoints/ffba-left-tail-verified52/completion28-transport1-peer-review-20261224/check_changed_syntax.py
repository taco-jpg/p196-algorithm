from pathlib import Path
import ast,hashlib,json,shlex
P=Path('/tmp/p196_completion28_transport1_peer_review')
EXPECTED={"transport_validation.json":"fccb480ddd21221823e411c243cdfe54c97f403285d3895d5d9f433113d7ae83","workflow.original.yml.txt":"d7ee6534fac64b3a4f9856de6f3ca1e1fb8d5e514edf95b7214e154da96c597c","workflow.transport1.yml.txt":"2f97a3b59a9b76487755f8daeed82ab8e194e863ea521ffd9b9e87d5e43a4c04","preservation_block.py.txt":"721a090f185f672afe9339ccd642215d9374102379cfc55fca4d4cb97080e13f"}
for name,pin in EXPECTED.items():
    path=P/name;raw=path.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=pin:
        assert raw.endswith(b'\n') and hashlib.sha256(raw[:-1]).hexdigest()==pin
        path.write_bytes(raw[:-1]);raw=raw[:-1]
    assert hashlib.sha256(raw).hexdigest()==pin
block=(P/'preservation_block.py.txt').read_text()
tree=ast.parse(block)
workflow=(P/'workflow.transport1.yml.txt').read_text()
curl_line=next(l.strip() for l in workflow.splitlines() if l.strip().startswith('curl --fail'))
tokens=shlex.split(curl_line)
assert tokens[0]=='curl'
values={flag:tokens[tokens.index(flag)+1] for flag in ['--retry','--retry-delay','--retry-max-time','--connect-timeout','--max-time','--output']}
assert values=={'--retry':'4','--retry-delay':'2','--retry-max-time':'90','--connect-timeout':'15','--max-time':'60','--output':'$RUNNER_TEMP/ffba_elan_init.sh'}
assert 'https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh' in tokens
assert workflow.index(curl_line)<workflow.index('sh "$RUNNER_TEMP/ffba_elan_init.sh"')
out={'schema':'completion28-transport1-peer-narrow-syntax/v1','status':'PASS',
 'execution_context':'LOCAL_NATIVE_DATA_ONLY_SYNTAX_CHECK',
 'changed_preservation_block_ast_parsed':True,'installer_tokens_checked':values,
 'controller_imported':False,'production_validator_executions':0,'workflow_executed':False,
 'curl_executed':False,'installer_executed':False,'compiler_calls':0,'checker_calls':0,
 'full_input_revalidations':0,'fixtures':0,'intake_calls':0,'artifact_downloads':0,'ref_updates':0}
(P/'syntax_validation.json').write_text(json.dumps(out,indent=2,sort_keys=True)+'\n')
print(json.dumps(out,indent=2))
