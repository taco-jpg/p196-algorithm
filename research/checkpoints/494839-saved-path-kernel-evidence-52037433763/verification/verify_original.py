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

ROOT=Path(__file__).resolve().parent
EXPECTED=json.loads("{\"ORIGINAL_JOB_LOG.txt\":{\"git_blob\":\"86f09b3d8eafa294c412957f46e89ad23efd71e0\",\"bytes\":355395,\"sha256\":\"a09a887d5b0b6838529db95e723c2a755cdec02967223e5f93bda3044eafa8f4\"},\"RESULT.json\":{\"git_blob\":\"06ff115aee90701e98d0301569183323f5b35e5a\",\"bytes\":54480,\"sha256\":\"f7ffa29a823c5170efa7b5a07cfb25bb66da90b313f7c4d27e2f228b7b057181\"},\"ORIGINAL_OBJECT.json\":{\"git_blob\":\"3ebddc8e457ca5a00f614e890806efa0d80f3579\",\"bytes\":134962,\"sha256\":\"b50dc1487e07a6e38463d404c8079faeb87b42b729d6c99c75e553e7886af1e3\"},\"STDOUT.txt\":{\"git_blob\":\"8fa4f924074430099856ff9ebee65ad9aaeab1dc\",\"bytes\":188,\"sha256\":\"bb6c4a22aed0e806615b2f9a66c801c71bb1f444ddcbac1384606c0ad9a20bdf\"},\"RESTORATION.json\":{\"git_blob\":\"0cbeb2b6e70b27d597a2e167a95470a928b4b189\",\"bytes\":181983,\"sha256\":\"8acd57655ade76e4b9ea8e46559fe8ddc40cddce655f3649dc9c5742174f32d1\"},\"INPUTS.json\":{\"git_blob\":\"3d498ca64b3e8dccf0d6a562660550e2ad5ee5e0\",\"bytes\":12390,\"sha256\":\"666e34bc8d220274badd5424f44d9c75a13dbb3f2d2bff5c9f4d3da1c51be584\"},\"METADATA_AUTHENTICATION.json\":{\"git_blob\":\"333e83f0c9bbf50841cc6126b96c904660dec1ff\",\"bytes\":10572,\"sha256\":\"29ae03978e0552607be936309534251271cb0eb802c7490b8654b32a24e9db73\"},\"intake_parser.js\":{\"git_blob\":\"6f52b8e4e0c4afc0b0e01c906966404a2b23b6d6\",\"bytes\":8554,\"sha256\":\"47f09b8f55e916b934cdd66776406b884e3d009209d281f499c055fc5da35615\"},\"STDERR.txt\":{\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\",\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"}}")
records={}
for filename,pin in EXPECTED.items():
 data=(ROOT/filename).read_bytes()
 verify_bytes(data,pin,filename)
 records[filename]=data
result=strict_json(records['RESULT.json'])
manifest=strict_json(records['RESTORATION.json'])
envelope=strict_json(records['ORIGINAL_OBJECT.json'])
metadata=strict_json(records['METADATA_AUTHENTICATION.json'])
require(metadata['status']=='COMPLETE_METADATA_PASS_RAW_DECODE_PENDING' and all(x['pass'] for x in metadata['checks']), 'metadata authentication')
require(len(result['subjects'])==1 and len(manifest['subjects'])==1,'one source')
subject=result['subjects'][0]; planned=manifest['subjects'][0]
require(subject['source']==planned['source']==envelope['source'],'source equality')
require(subject['module']==planned['module']==envelope['module'],'module equality')
require(subject['execution']==envelope['execution'],'process equality')
require(subject['object']==subject['retained_original_object']==envelope['original_object'],'object equality')
require(envelope['encoding']=='gzip+base64' and envelope['compressed_bytes']<=8*1024*1024 and subject['object']['bytes']<=32*1024*1024,'bounded original object')
compressed=base64.b64decode(envelope['data'],validate=True)
compressed_pin=verify_bytes(compressed,{'bytes':envelope['compressed_bytes'],'sha256':envelope['compressed_sha256']},'compressed original')
raw=bounded_gzip(compressed,subject['object'])
axioms=audit_axioms(records['STDOUT.txt'].decode('utf-8'),subject['module'],planned['axiom_commands'])
require(axioms==subject['axioms'],'exact original axiom records')
require(subject['execution']['returncode']==0 and subject['execution']['termination'] is None,'original process pass')
require(records['STDERR.txt']==b'','empty original stderr')
for name,data in [('ORIGINAL.olean.bin',raw),('ORIGINAL_OBJECT.gzip',compressed)]:
 with (ROOT/name).open('xb') as out:out.write(data)
 (ROOT/name).chmod(0o444)
auth={'schema':'p196-saved-kernel-original-object-authentication-v1','status':'ORIGINAL_KERNEL_PASS_RAW_GZIP_AND_AXIOMS_REVALIDATED','metadata_authentication':EXPECTED['METADATA_AUTHENTICATION.json'],'original_result':EXPECTED['RESULT.json'],'original_job_log':EXPECTED['ORIGINAL_JOB_LOG.txt'],'original_envelope':EXPECTED['ORIGINAL_OBJECT.json'],'run_id':52037433763,'job_id':160898062482,'attempt':1,'head_sha':result['activation']['commit'],'module':subject['module'],'source':subject['source'],'object':pin_bytes(raw),'compressed':compressed_pin,'original_execution':subject['execution'],'axioms':axioms,'toolchain':result['toolchain'],'qualified_forward_original':result['qualified_forward_original'],'original_import_qualifications_preserved':True,'original_job_log_requests':1,'original_artifact_acquisitions':0,'new_compiler_invocations':0,'raw_installations':0,'canonical_acceptance':False,'ledger_adoption':False}
output=(json.dumps(auth,indent=2)+'\n').encode()
with (ROOT/'AUTHENTICATION.json').open('xb') as out:out.write(output)
print(json.dumps({'status':auth['status'],'authentication':pin_bytes(output),'object':auth['object'],'compressed':compressed_pin,'axioms':axioms}))
