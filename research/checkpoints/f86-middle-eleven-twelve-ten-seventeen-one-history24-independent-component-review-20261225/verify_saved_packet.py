import gzip, hashlib, json, pathlib, stat
ROOT = pathlib.Path("/workspace/scratch/root64-seventeen-one-history24")
OUT = pathlib.Path("/workspace/scratch/audit-seventeen-one-history24-review-0001")
EXPECTED = json.loads(r'''{"EXACT_HELPER_COPIES.json":{"bytes":925,"sha256":"a92458035325e6c5cf3cab7f4178fe4659fc3d1275abf84509634c68fb960c7e","git_blob_sha1":"430439da07633c761c2d352a8b58b472087a6d76","mode":"100644"},"LEAN_VERIFICATION.json":{"bytes":4580,"sha256":"8bd0715e6043fdd713e26ba31e7b629133b66c3a412c5354145b08ff41585336","git_blob_sha1":"2a3462c02ee8e9899b33a86204394f900044e462","mode":"100644"},"OBJECT_ENCODING.json":{"bytes":540,"sha256":"a0390dce7e256a29cdbfbaa77507e75932b6838f8be56afb80bc076b4faef3f1","git_blob_sha1":"d2ad9b9f31c0cdd537e66265ca73a8efac5ffede","mode":"100644"},"README.md":{"bytes":730,"sha256":"4a086b1f313956f7f1855aef0d7c42c08eaf68c547e50b49caf7cbefa40fcf95","git_blob_sha1":"39235e081ecea683de87a59623ea4d50671a4970","mode":"100644"},"RESULT_AND_SCOPE.json":{"bytes":7328,"sha256":"aaca8f0faeb3d29a6e6e894723520283c230b583dc4589c9af979a4a14dce122","git_blob_sha1":"779459ad29f7dacbb0c5e94223fe471d215e9d1a","mode":"100644"},"SeventeenOneHistory24.lean":{"bytes":12690,"sha256":"d62ca0f11ab72ae2a5e2339ba539e923dc79cc3b911cee6a7e347877b8f9c288","git_blob_sha1":"4ebe81292bc75b7acad05ee876d2c7bbe603d032","mode":"100644"},"SeventeenOneHistory24Audit.lean":{"bytes":3501,"sha256":"621bea9bf606b7bcf6e7c7b78ea74a557c346d15c72097aea77edb611bf16d97","git_blob_sha1":"2459e996f6d5288dbe8d3fcc1beeb008ab54d008","mode":"100644"},"compile.log":{"bytes":236,"sha256":"68228dbe62113d3f769314f98c4b6130880a2d7314d00f30c49a133850900793","git_blob_sha1":"11a66578ee9de5d5c6aa4d3c0744422df042449a","mode":"100644"},"failed_attempt1/LEAN_VERIFICATION.json":{"bytes":2131,"sha256":"9799ae626072208fe514b5fc673a5a310ec4ffd64b2637fb38c3a5b10674f1ff","git_blob_sha1":"5628cc99a3177e8c97490df9c70071252c0bccb2","mode":"100644"},"failed_attempt1/SeventeenOneHistory24.lean":{"bytes":12527,"sha256":"9fcf65561bc782de7206c55f65845a1e4ab2041eaa7253bf22674d021e344510","git_blob_sha1":"0529a00b5a9b59b15c27ae9bcc908617a06d8c89","mode":"100644"},"failed_attempt1/SeventeenOneHistory24Audit.lean":{"bytes":3392,"sha256":"6d2d5530d0fc4c36dbc015e64c1ef1c2e6d9f839a5519125f930042810e73840","git_blob_sha1":"10254300e4b1f4482c129988add791ea3b3cbb9c","mode":"100644"},"failed_attempt1/compile.log":{"bytes":1454,"sha256":"160b6e655f6125230bca2bba43172d16fee78dd52497d4ba2f8b448eaa43bd9a","git_blob_sha1":"f6e793aed91943e7f686bcd3ab983b93d92a351f","mode":"100644"},"failed_attempt1/verify_three_stages.py":{"bytes":4414,"sha256":"9c548a34e164f5268ca3df4e39586314b12095bb863fed033ad96564e33829dc","git_blob_sha1":"fb00282d7921da6580ecadaefa284a893d35fa03","mode":"100644"},"imported_audit.log":{"bytes":236,"sha256":"68228dbe62113d3f769314f98c4b6130880a2d7314d00f30c49a133850900793","git_blob_sha1":"11a66578ee9de5d5c6aa4d3c0744422df042449a","mode":"100644"},"official_replay.log":{"bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","git_blob_sha1":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","mode":"100644"},"verify_three_stages.py":{"bytes":5018,"sha256":"ccd23a5fe0cd3762a272774c25a4211c6ad6a5d7b0c0d1c7da7d0216116236b1","git_blob_sha1":"762465f2ddfdd529a0782726c4fd5558399cf13c","mode":"100644"}}''')
ENCODING = json.loads(r'''{"schema":1,"encoding":"gzip","path":"SeventeenOneHistory24.olean.gz","object":{"bytes":1201304,"sha256":"60cefa2a7f625d2efde14904fcd00fd08965c5fdb3a8afe61373671a7ecf898f","git_blob_sha1":"5454aad38cbec2359470ba0cc118c070a87a8168","mode":"100644"},"compressed":{"bytes":399506,"sha256":"0281cd73d604f2d2f1a4ff9296402cb68c0c8bc0042003c52ffed5219ece5555","git_blob_sha1":"03a1d6ebe4a493a8fa9978c6d753c5669a19d591","mode":"100644"},"decompression_roundtrip":true}''')
def fingerprint(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"mode":"100644"}
def read_regular(path):
    st=path.lstat()
    assert stat.S_ISREG(st.st_mode) and not path.is_symlink(),str(path)
    return path.read_bytes(), stat.S_IMODE(st.st_mode)
rows=[]
for name,pin in EXPECTED.items():
    data,mode=read_regular(ROOT/name)
    assert fingerprint(data)==pin,name
    rows.append({"path":name,"binding":pin,"regular_file":True,"permission":mode})
compressed,cmode=read_regular(ROOT/ENCODING["path"])
assert fingerprint(compressed)==ENCODING["compressed"]
decoded=gzip.decompress(compressed)
assert fingerprint(decoded)==ENCODING["object"]
raw,rmode=read_regular(ROOT/"SeventeenOneHistory24.olean")
assert decoded==raw
assert cmode==0o644 and rmode==0o644
report={"schema":1,"status":"PASS_DATA_ONLY_SAVED_GZIP_AND_OBJECT","candidate":"38545793761b71dd78ce2f132e589b663615de24","text_files":rows,"compressed":fingerprint(compressed),"raw_object":fingerprint(decoded),"gzip_read_matches_complete_saved_Git_carrier":True,"decompression_count":1,"decoded_bytes_equal_existing_raw_object":True,"gzip_permission":cmode,"raw_object_permission":rmode,"reviewer_native_invocations":0,"reviewer_original_requests":0,"reviewer_compact_decoder_invocations":0,"reviewer_original_verifier_invocations":0}
OUT.mkdir(parents=True,exist_ok=True)
(OUT/"SAVED_OBJECT_DATA.json").write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report,indent=2))
