from pathlib import Path
import hashlib,json,re,ast
root=Path(__file__).resolve().parent
b=(root/'accepted_bindings37_original.py').read_bytes();assert hashlib.sha256(b).hexdigest()=='5ef93b2e126cf0242b99a91fa07475ca29658040fb64be34b9167f9882859fc6'
s=b.decode()
changes=json.loads("{\"31576\":\"17756\",\"270000\":\"414656\",\"OriginalBindings37\":\"OriginalCore37\",\"p196-serotine59-originalbindings37-gate-v1\":\"p196-serotine59-originalcore37-gate-v1\",\"93fb1c6bda7147a76e4dc719e1d1e3ad16988090afc5bb4554f749ca0f2a870b\":\"8298c260b0f779da5ed1d73b5bb668b02a800df2517405c82895692064a9016e\",\"63c40d94a99e07c2130615b3ed7a21a3fe23d4cdbee38dfc88417d2c31488cc3\":\"9bef19e3e24bb56ea5495e529ad2eb1d2cde9c9c95efd369b2c5f3d7b0e2b358\",\"30dc256def6a3b5d3ab890d1f84d8d291d1ff7690255f4250714bf157af48201\":\"b23a550857a0463d5638161c21e5ce23726756a4114684561804ac3dc1cee0ff\",\"e0f332ec30d9196595e82310b06eb1ce9f21fdb9a3694b452bfeca6254acf7fa\":\"ebbe6d52172d68fc5d50c03fab25302f3558c6128a5618c70f20086d0cd00779\",\"3c7383d24859cdc78ea511bb18b5aebc45a92980cd2a846b17015cdd732b58e6\":\"f03d24cc0e5eeca67b199de227bf1cd300eabdaac72478a1d91bb6c844827514\",\"f64a52d13e805a81e19d00d32db1d56efb94c35df0e7ba4f2c924a5e60b7d46d\":\"c457f8e8ade39d7d8b1bf011634d1158f9dafd2c8d8fe169ff8c6c4c6239337c\",\"len(rows) == len(index) == 190\":\"len(rows) == len(index) == binding['manifest_file_count']\",\"len(dependencies) == 104\":\"len(dependencies) == 106\",\"51658666579\":\"51663458755\",\"159682212201\":\"159698081312\",\"17797312501\":\"17799133673\",\"Accepted bindings\":\"Accepted Core37\",\"exact111\":\"exact3\"}")

for old,new in changes.items():
 assert old in s,old
 s=s.replace(old,new)
s=re.sub(r'\b111\b','3',s)
s=re.sub(r'^(PACKAGE_SHA256|PACKAGE_BYTES|MANIFEST_SHA256) = .*\n','',s,flags=re.M)
for old,new in [('PACKAGE_SHA256',"binding['package_sha256']"),('PACKAGE_BYTES',"binding['package_bytes']"),('MANIFEST_SHA256',"binding['manifest_sha256']")]:s=s.replace(old,new)
marker='def restore(package, envroot, run, dependencies, expected_limits, lean_pin):\n'
extra='''    # The calling intake pins this descriptor before restoration/native execution.
    binding_path = Path(__file__).resolve().parent.parent / 'Core37_ACCEPTED.json'
    binding_raw = binding_path.read_bytes()
    binding = json.loads(binding_raw)
    inputs.require(binding['schema'] == 'p196-r59-core37-accepted-package-binding-v1'
                   and binding['status'] == 'ACTUAL_ACCEPTED'
                   and binding['module'] == MODULE
                   and binding['source_sha256'] == SOURCE_SHA256
                   and binding['object_sha256'] == OBJECT_SHA256
                   and binding['receipt_sha256'] == RECEIPT_SHA256
                   and binding['workflow_run_id'] == 51663458755
                   and binding['job_id'] == 159698081312
                   and binding['original_artifact_id'] == 17799133673
                   and binding['workflow_head_sha'] == 'd202dd65c38c096f74face58ab01d9eb91d5a812',
                   'Accepted Core37 descriptor has a different proof identity')
'''
assert s.count(marker)==1;s=s.replace(marker,marker+extra)
marker="        intake_raw = archive.read('intake/intake.json', INTAKE_SHA256)\n"
extra='''        prior = receipt['originalbindings37_prerequisite']
        inputs.require(receipt['accepted_bindings37_controller_sha256']
                       == '5ef93b2e126cf0242b99a91fa07475ca29658040fb64be34b9167f9882859fc6'
                       and prior['status'] == 'ACTUAL_ACCEPTED_OBJECT_RESTORED'
                       and prior['receipt_sha256']
                       == '93fb1c6bda7147a76e4dc719e1d1e3ad16988090afc5bb4554f749ca0f2a870b'
                       and prior['object_sha256']
                       == '30dc256def6a3b5d3ab890d1f84d8d291d1ff7690255f4250714bf157af48201'
                       and prior['new_native_calls'] == 0,
                       'Accepted Core37 original Bindings37 dependency differs')
'''
assert s.count(marker)==1;s=s.replace(marker,extra+marker)
s=s.replace("'intake.json': intake_raw, 'ImportedAudit.lean': audit_raw,","'intake.json': intake_raw, 'ImportedAudit.lean': audit_raw,\n                     'Core37_ACCEPTED.json': binding_raw,")
ast.parse(s);p=root/'accepted_core37.py';p.write_text(s)
r={'schema':'p196-r59-core37-restoration-helper-derivation-v1','template_sha256':hashlib.sha256(b).hexdigest(),'helper_sha256':hashlib.sha256(s.encode()).hexdigest(),'bytes':len(s.encode()),'required_original_dependency_file_count':106,'restored_dependency_file_count':108,'native_calls':0,'status':'SOURCE_ONLY_PENDING_PACKAGE_INTAKE_CHECK_AND_INDEPENDENT_REVIEW','replacements':changes}
(root/'accepted_core37_derivation.json').write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='replacements'},indent=2))

