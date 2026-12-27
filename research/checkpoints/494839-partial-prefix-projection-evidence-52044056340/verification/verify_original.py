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
EXPECTED=json.loads("{\"ORIGINAL_JOB_LOG.txt\":{\"git_blob\":\"e9d0d37c3cc11f4cd84d7212620048e5a575a070\",\"bytes\":279805,\"sha256\":\"29c7c4090dbe2e995b030c9f9f904bb999462a52fa45861de90f5a120afedb30\"},\"RESULT.json\":{\"git_blob\":\"8f0369ec4e7839cc6fb2037b29322a26d66d15ec\",\"bytes\":39075,\"sha256\":\"b7364d7c67d7a82a3addd5a33670541ebb242c984bd63c61fac713b37c172b69\"},\"ORIGINAL_OBJECT.json\":{\"git_blob\":\"6a72b703af60926a2f0558521092698f26701ff7\",\"bytes\":107015,\"sha256\":\"7db027bea6d054254f695ec9c7d56779c5eb379da99757f6e8ca5fd86f5673a7\"},\"STDOUT.txt\":{\"git_blob\":\"eea20e04c07f31b1a0f37d22ae2653c716d7ff4e\",\"bytes\":357,\"sha256\":\"fc7c3d588ad43450c68f280860544a4a6eb9fbfc346f276132e984357aea9aab\"},\"STDERR.txt\":{\"git_blob\":\"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391\",\"bytes\":0,\"sha256\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"},\"RESTORATION.json\":{\"git_blob\":\"0dd3c18ea15c7cd51fd80c0cd3a5af8f6a51b120\",\"bytes\":172136,\"sha256\":\"9681c8e301742748a8f4cfbf5363ce9c61d4dfc571ff7ebd4eb0c574eb2ef62d\"},\"INPUTS.json\":{\"git_blob\":\"0754d2ca8830ebcb53631c58c2a023fc9f7e6ce3\",\"bytes\":23664,\"sha256\":\"dd4341cab356c4816970dcfc2a49ce900bdf6737d033a3887408fec5355ece1b\"},\"METADATA_AUTHENTICATION.json\":{\"git_blob\":\"9e9febcd2d7df788d0fc534adf5366e06cb887d1\",\"bytes\":13938,\"sha256\":\"2c3c1b2c95c80e1863196465741edfaad453cee26263d535c5e525c2f4337899\"},\"intake_parser.js\":{\"git_blob\":\"19c19215bae30cbf05955b8d3e1c646929712170\",\"bytes\":8687,\"sha256\":\"c7de7aa9157ac8f0ce58036d190f50883d232c7413317b42d8a574b42a1afc24\"}}")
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
auth={'schema':'p196-partial-prefix-projection-original-object-authentication-v1','status':'ORIGINAL_PROJECTION_PASS_RAW_GZIP_AND_AXIOMS_REVALIDATED','metadata_authentication':EXPECTED['METADATA_AUTHENTICATION.json'],'original_result':EXPECTED['RESULT.json'],'original_job_log':EXPECTED['ORIGINAL_JOB_LOG.txt'],'original_envelope':EXPECTED['ORIGINAL_OBJECT.json'],'run_id':52044056340,'job_id':160919344016,'attempt':1,'head_sha':result['activation']['commit'],'module':subject['module'],'source':subject['source'],'object':pin_bytes(raw),'compressed':compressed_pin,'original_execution':subject['execution'],'axioms':axioms,'toolchain':result['toolchain'],'original_import_qualification_rows':manifest['foundation_bundle']['selected'],'original_import_qualifications_preserved':True,'original_job_log_requests':1,'original_artifact_acquisitions':0,'new_compiler_invocations':0,'raw_installations':0,'canonical_acceptance':False,'ledger_adoption':False}
output=(json.dumps(auth,indent=2)+'\n').encode()
with (ROOT/'AUTHENTICATION.json').open('xb') as out:out.write(output)
print(json.dumps({'status':auth['status'],'authentication':pin_bytes(output),'object':auth['object'],'compressed':compressed_pin,'axioms':axioms}))
