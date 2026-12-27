import base64,gzip,hashlib,io,json,re
from pathlib import Path
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def pin_bytes(data):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest(),
        "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
    }

def verify_bytes(data, expected, label):
    actual = pin_bytes(data)
    for key in ("bytes", "sha256", "git_blob"):
        if key in expected:
            require(actual[key] == expected[key], label + ": " + key + " mismatch")
    return actual

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs)

def bounded_gzip(data, expected):
    with gzip.GzipFile(fileobj=io.BytesIO(data), mode="rb") as stream:
        raw = stream.read(expected["bytes"] + 1)
        require(len(raw) == expected["bytes"], "gzip output size mismatch")
        require(stream.read(1) == b"", "gzip output overflow")
    verify_bytes(raw, expected, "decompressed original")
    return raw

def audit_axioms(text, module, commands):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                         re.MULTILINE)
    records = []
    for match in pattern.finditer(text):
        axioms = [] if match.group(2) is None else [x.strip() for x in match.group(2).split(",") if x.strip()]
        require(set(axioms) <= ALLOWED_AXIOMS, "unapproved axiom")
        records.append({"declaration": match.group(1), "axioms": axioms})
    require(len(records) == len(commands), "axiom-print count")
    namespace = module.removeprefix("P196.")
    for record, command in zip(records, commands):
        expected = command if command.startswith((namespace + ".", "W20ScalarT240.")) else namespace + "." + command
        name = record["declaration"]
        require(name == expected or name.endswith("." + expected), "axiom declaration identity")
    return records
ROOT=Path('/dev/shm/p196_native65_intake_52017555127')
MEM=ROOT/'original_members'
EVID=MEM/'p196-terminal53-65-source-evidence'
EXPECTED=json.loads("{\"result\":{\"git_blob\":\"bc608fbd437eb6594a107f4e58e3aab04740c947\",\"bytes\":316131,\"sha256\":\"b2fda503505df3a06332076013c97a865fa00a46bdb96c697cab00a5e8663cea\"},\"restoration\":{\"git_blob\":\"8f9d6378df1afb2ff9c8d014067248e120a3b7ff\",\"bytes\":387978,\"sha256\":\"0e15230308f81dbc3c2f1e665e5c5c1299618928823677fab35c84eee3527604\"},\"inputs\":{\"git_blob\":\"d2ffae04f2dc35e55a10b5c1822bbab9f53bfcea\",\"bytes\":19350,\"sha256\":\"8fa74a7fe4b9f6fd53a4cdf7309f7eb2ecc6c8085b8c5a3f38482cd892f04ec4\"},\"controller\":{\"git_blob\":\"85c73ddd3f3987f88023bd9640864f3682006652\",\"bytes\":85613,\"sha256\":\"175c287024e9a0b4b48f4ade1b8fde02dc6854ed953c8053269172fa2db36ca4\"},\"fixture\":{\"git_blob\":\"0f8bb81b5a728fd1a48f7eed5235ca95e2200f73\",\"bytes\":58060,\"sha256\":\"6906aba8a344e5f71f932b70bedfc926fb7834aef8deab99dd7e256d326adbd4\"}}")
def original(path,expected=None):
 data=path.read_bytes()
 if expected is not None:verify_bytes(data,expected,str(path))
 return data
result_raw=original(EVID/'RESULT.json',EXPECTED['result']);result=strict_json(result_raw)
manifest_raw=original(EVID/'RESTORATION.original.json',EXPECTED['restoration']);manifest=strict_json(manifest_raw)
input_raw=original(EVID/'INPUTS.original.json',EXPECTED['inputs']);inputs=strict_json(input_raw)
require(result['activation']['commit']=='4d580d3c5ac67459fd671a013aef3b898a94fd67' and result['activation']['run_id']=='52017555127' and result['activation']['run_attempt']==1,'original run activation')
require(inputs['controller']==EXPECTED['controller'] and inputs['tests']==EXPECTED['fixture'],'frozen original controls')
require(len(result['subjects'])==65 and len(manifest['subjects'])==65,'scope65')
require(result['old_source_compiles']==0 and result['old_proof_replays']==0 and result['original_actions_artifact_downloads']==0,'no original proof replay')
require(result['restored_original_count']==55 and result['canonical_acceptance'] is False and result['ledger_changed'] is False,'qualification')
tool_raw=original(EVID/'TOOLCHAIN.json');tool=strict_json(tool_raw)
require(tool==result['toolchain'],'whole original toolchain record')
require(tool['asset_id']==250981932 and tool['bytes']==343842845 and tool['version']=='Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n','official toolchain metadata')
foundation_raw=original(EVID/'FOUNDATION_RESTORATION.json');foundation=strict_json(foundation_raw)
require(foundation==result['foundation'],'whole original foundation record')
require(foundation['selected']==manifest['foundation_bundle']['selected'],'original foundation selected rows')
require(foundation['inspection']['selected_object_files']==50,'foundation count')
fixture_raw=original(MEM/'p196-terminal53-65-source-fixtures/RESULT.json');fixture=strict_json(fixture_raw)
require(fixture['status']=='PASS' and fixture['tests_run']==35 and fixture['required_tests']==35 and not fixture['errors'] and not fixture['failures'] and not fixture['skipped'],'original fixture pass')
require(fixture['controller']==EXPECTED['controller'] and fixture['tests']==EXPECTED['fixture'] and fixture['restoration']==EXPECTED['restoration'],'original fixture input pins')
outer_raw=original(MEM/'p196-terminal53-65-source-control/PROCESS.json');outer=strict_json(outer_raw)
require(outer['returncode']==1 and outer['stdout_tee_returncode']==0 and outer['run_id']=='52017555127' and outer['run_attempt']=='1','original outer outcome')
for kind in ['stdout','stderr']:verify_bytes(original(MEM/('p196-terminal53-65-source-control/'+kind.upper()+'.txt')),outer[kind],'whole original outer '+kind)
subject_names={r['module'] for r in manifest['subjects']}
passed_names={r['module'] for r in result['subjects'] if r['status']=='OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS'}
require(len(passed_names)==18 and len([r for r in result['subjects'] if r['status']=='OFFICIAL_COMPILE_FAILED'])==33 and len([r for r in result['subjects'] if r['status']=='BLOCKED_BY_FAILED_SUBJECT'])==14,'original statuses')
records=[];all_processes=0
for actual,spec in zip(result['subjects'],manifest['subjects']):
 module=spec['module'];require(actual['module']==module and actual['source_git_blob']==spec['source']['git_blob'],'source order')
 source_path=EVID/'sources'/(module+'.lean.txt');source_raw=original(source_path,spec['source'])
 if 'execution' not in actual:
  require(actual['status']=='BLOCKED_BY_FAILED_SUBJECT','uninvoked status');continue
 all_processes+=1;directory=EVID/'subjects'/module
 process_raw=original(directory/'PROCESS.json');process=strict_json(process_raw)
 require(process==actual['execution'],'whole original process')
 stdout_raw=original(directory/'STDOUT.txt',process['stdout']);stderr_raw=original(directory/'STDERR.txt',process['stderr'])
 require(actual['prior_status']==spec['prior_status'],'original prior status')
 if actual['status']!='OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS':continue
 require(process['returncode']==0 and process['termination'] is None,'successful original process')
 require(process['command'][1]=='-j1' and process['address_space_limit_bytes']==6442450944 and process['wall_limit_seconds']==1200,'original bounds')
 require(actual['source']==spec['source'],'successful source')
 require(actual['object']==actual['retained_original_object'] and 0<actual['object']['bytes']<=67108864,'raw object record')
 raw_path=directory/'ORIGINAL.olean.bin';raw=original(raw_path,actual['object'])
 duplicate_path=MEM/'p196-terminal53-65-source-work'/'new-lib'/Path(*module.split('.')).with_suffix('.olean')
 require(original(duplicate_path,actual['object'])==raw,'original output duplicate')
 envelope_raw=original(directory/'ORIGINAL_OBJECT.json');envelope=strict_json(envelope_raw)
 require(envelope['schema']=='p196-cp114-original-official-object-v1' and envelope['module']==module and envelope['source']==spec['source'] and envelope['original_object']==actual['object'] and envelope['execution']==process,'original envelope records')
 require(envelope['encoding']=='gzip+base64' and envelope['old_object_recompiled'] is False and envelope['canonical_acceptance'] is False and envelope['inherited_research_distribution_qualification_preserved'] is True,'envelope qualification')
 compressed=base64.b64decode(envelope['data'],validate=True)
 verify_bytes(compressed,{'bytes':envelope['compressed_bytes'],'sha256':envelope['compressed_sha256']},'original compressed stream')
 require(bounded_gzip(compressed,actual['object'])==raw,'bounded envelope raw identity')
 audits=audit_axioms(stdout_raw.decode('utf-8'),module,spec['axiom_commands'])
 require(audits==actual['axioms'],'exact printed axiom records')
 prerequisites=subject_names.intersection(manifest['imports'][module]);require(prerequisites<=passed_names,'successful dependency closure')
 records.append({'module':module,'source':spec['source'],'prior_status':actual['prior_status'],'original_status':actual['status'],'execution':process,'process_pin':pin_bytes(process_raw),'source_member':str(source_path.relative_to(MEM)),'stdout':pin_bytes(stdout_raw),'stderr':pin_bytes(stderr_raw),'raw_object':actual['object'],'raw_member':str(raw_path.relative_to(MEM)),'envelope':pin_bytes(envelope_raw),'envelope_member':str((directory/'ORIGINAL_OBJECT.json').relative_to(MEM)),'compressed':pin_bytes(compressed),'bounded_gzip_raw_identity':'PASS','axioms':audits,'expected_commands':spec['axiom_commands'],'new_subject_dependencies':sorted(prerequisites)})
require(all_processes==51 and all_processes==result['native_invocations'],'complete invocation count')
record={'schema':'p196-native65-original-outcome-and-object-authentication-v1','status':'18_ORIGINAL_SUCCESSES_RAW_ENVELOPE_AND_AXIOMS_REVALIDATED','run_id':52017555127,'job_id':160834030576,'attempt':1,'head_sha':'4d580d3c5ac67459fd671a013aef3b898a94fd67','result':pin_bytes(result_raw),'inputs':pin_bytes(input_raw),'restoration':pin_bytes(manifest_raw),'official_toolchain':pin_bytes(tool_raw),'foundation':pin_bytes(foundation_raw),'original_fixture':pin_bytes(fixture_raw),'original_outer_process':pin_bytes(outer_raw),'counts':{'passed':18,'failed':33,'blocked':14,'invocations':51,'raw_object_bytes':sum(r['raw_object']['bytes'] for r in records),'printed_axioms':sum(len(r['axioms']) for r in records)},'successful_originals':records,'original_55_import_qualifications_preserved':True,'prior_native103_unknown_preserved':result['prior_native103_unknown'],'original_GitHub_artifact_acquisitions':1,'original_job_log_requests':1,'first_log_status':'UNKNOWN_TRANSPORT_CLOSED_NO_CONTENT','raw_installations':0,'new_Lean_invocations':0,'canonical_acceptance':False,'ledger_changed':False}
out=(json.dumps(record,indent=2)+'\n').encode()
with (ROOT/'AUTHENTICATION.json').open('xb') as f:f.write(out)
print(json.dumps({'authentication':pin_bytes(out),'status':record['status'],'counts':record['counts'],'lateforward':records[0]}))
