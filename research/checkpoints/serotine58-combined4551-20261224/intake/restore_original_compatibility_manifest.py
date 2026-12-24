import collections,hashlib,json,re,tarfile,zipfile,base64,os,sys
from pathlib import Path
PARAM=json.loads(base64.b64decode("eyJzcGVjcyI6eyJCTm9uZnVsbFN1ZmZpeE51bWVyaWMiOnsiZmlsZSI6IlAxOTZfTm9uZnVsbEJfU3VmZml4TnVtZXJpY19WZXJpZmllZC50YXIuZ3oiLCJzaGEyNTYiOiJmZDZhODNmMjQ1OTBkMmFlYmM0MTk5OWM0NDc2MTA4ZjRjY2Q2MDA2ZDQxMGFjNzExYjNlZTIxNWQwNDQxMjk2IiwiYnl0ZXMiOjMwMzEzOSwiZ2l0X2Jsb2IiOiI1ZmUwMTQ3YjY5NDg3YzJmZGViZGJhOTBmMzVmY2JiNDE3NGE2ZDI0IiwiY29tbWl0IjoiOWZkNjNkYTU0NTQ5NmI1YTg2ZThjYTQzMWIzNmU4NWExZmY2Y2UzZiIsInBhdGgiOiJyZXNlYXJjaC9jaGVja3BvaW50cy9zZXJvdGluZTEzLW5vbmZ1bGwtYi0yMDI2MTIyNC9taW5pbXVtX3dpZHRoL1AxOTZfTm9uZnVsbEJfU3VmZml4TnVtZXJpY19WZXJpZmllZC50YXIuZ3oiLCJzb3VyY2Vfc2hhMjU2IjoiNWU5YWZmMWUwYWJlMGYxZGVmM2IwNjhjZWVkMDEzM2Q4OWIxOWQ4ZTlhN2E5NWE0ODc4MjA1NTY1YTQ2OTBhMyIsIm9iamVjdF9zaGEyNTYiOiIxMGVmODc5ZDZmZjJmZjkxM2U1ZjQ5ZmU5Y2Y1MmQzYzdmNzlmNzlhNjZjYjdjNjM5YjMwMTc0MmRlNDkxYzdiIn0sIkJOb25mdWxsU3VmZml4Ijp7ImZpbGUiOiJQMTk2X05vbmZ1bGxCX1BoeXNpY2FsQW5kSGlzdG9yeV9DaGVja3BvaW50LnRhci5neiIsInNoYTI1NiI6IjQ0OThjMWE3YjMyZTAwODMxZjc0NjQ4ZjAwYTVkNjc3YWIyNTUxOTVkNjVjODYxMmIzYmMwYjM4ODdjNjUyYmUiLCJieXRlcyI6NzgwNjYzLCJnaXRfYmxvYiI6IjQ3NTZmYmYxYTM2ZmJjMjEwMzdkYzdkNTJiY2Y3Mjc1MTlkYTlhN2YiLCJjb21taXQiOiJjYTI5ZmY4OGM5MjE3MzJhMTNhNDczZTAxYjUzMDYwNGNhOGFjZTY3IiwicGF0aCI6InJlc2VhcmNoL2NoZWNrcG9pbnRzL3Nlcm90aW5lMTMtbm9uZnVsbC1iLTIwMjYxMjI0L3BoeXNpY2FsX2FuZF9oaXN0b3J5L1AxOTZfTm9uZnVsbEJfUGh5c2ljYWxBbmRIaXN0b3J5X0NoZWNrcG9pbnQudGFyLmd6Iiwic291cmNlX3NoYTI1NiI6IjY2NzMzOGFjNzE2YTUzMDNmOGY1MTE2MjMxNTQ4YzY2MGNjOWFlYjI3MGQwNzliYzY4Zjk0YTgyODRkNmM4ODciLCJvYmplY3Rfc2hhMjU2IjoiMzU0MDM1OWZkMmQwNDgwMWFlYWM5OTlkZWZkZmE0YmM5ZDM5NDg5YjBmMDFhYjNhNjgzZmMxODMxMGQ5ZTJhMyJ9LCJCTm9uZnVsbE1pbmltdW1XaWR0aCI6eyJmaWxlIjoiUDE5Nl9Ob25mdWxsQl9NaW5pbXVtV2lkdGhfVmVyaWZpZWQudGFyLmd6Iiwic2hhMjU2IjoiMDcxMmZjY2I1YTg2YjE3YTQzYzRjNDA1YjUwNTE0ZjRmZjlkZDZhOWU3ZGQ3NDJkZDA2YzIwMzRjMjkxMzJmOCIsImJ5dGVzIjo0NzcyNTQsImdpdF9ibG9iIjoiYjJjNTU0ODIyNzQ5YTMxOTljZDU5ZWIxZTU5YWQ4MWY4MzMyZTc4NiIsImNvbW1pdCI6IjBjMDY5MTU5YjNmOTk5ZGU0MjQ4ZjgxYzZhODdmYmIyNWIyNzcxNjciLCJwYXRoIjoicmVzZWFyY2gvY2hlY2twb2ludHMvc2Vyb3RpbmUxMy1ub25mdWxsLWItMjAyNjEyMjQvbWluaW11bV93aWR0aF92ZXJpZmllZC9QMTk2X05vbmZ1bGxCX01pbmltdW1XaWR0aF9WZXJpZmllZC50YXIuZ3oiLCJzb3VyY2Vfc2hhMjU2IjoiZjI1ZmE0MDdkYTQ4MTAzYWIxYTk3ZjA1NDMwODJjNzNmMGM2MjZmY2EwYTg3MGY1NWY5MzgwNjAxZjMwMTI2ZiIsIm9iamVjdF9zaGEyNTYiOiIwY2Q5Yzc1YzE0OWEyNzJhYTUyM2NkZmNmNmQ2ZGI2MWFkYzZmYzFlOTYzNmQ3MzA1NzMxNjdhYTdjMTQwOTU2In19LCJjb25zdW1lciI6ImltcG9ydCBQMTk2LkRpcmVjdDE5Nk92ZXJmbG93LkZpcnN0SGl0VW5pZm9ybUZyb250aWVyXG5pbXBvcnQgUDE5NlJlc2VhcmNoMTMuQk5vbmZ1bGxNaW5pbXVtV2lkdGhcblxuLy0hXG5Db21iaW5lIHRoZSBhY2NlcHRlZCB1bmlmb3JtIEEgd2lkdGggd2l0aCB0aGUgYWNjZXB0ZWQgc3RyaWN0IG5vbmZ1bGwgQiB3aWR0aC5cblRoZSBlbnRpcmUgQSBjbGF1c2UgaXMgZGVmaW5pdGlvbmFsbHkgdW5jaGFuZ2VkLiBUaGUgQiBjbGF1c2UgcmV0YWlucyBpdHMgc2FtZVxuY2Fub25pY2FsIHByZWRlY2Vzc29yIGFuZCBldmVyeSBleGlzdGluZyBwcmVtaXNlLCBjaGFuZ2luZyBvbmx5IDIqbSs4IHRvIDIqbSs5LlxuVGhpcyBpcyBhIG5lY2Vzc2FyeSBmaXJzdC1oaXQgY29uZGl0aW9uLCBub3QgYWxsLXRpbWUgYXZvaWRhbmNlLlxuLS9cbm5hbWVzcGFjZSBEaXJlY3QxOTZPdmVyZmxvdy5GaXJzdEhpdENvbWJpbmVkRnJvbnRpZXJcbm9wZW4gTHljaHJlbDE5NiBEZWNpbWFsRGlnaXRzIEZvbGRlZERlY2ltYWwgU2V2ZW5Db2x1bW5Qcm9qZWN0aW9uXG5zZXRfb3B0aW9uIGF1dG9JbXBsaWNpdCBmYWxzZVxuc2V0X29wdGlvbiBFbGFiLmFzeW5jIGZhbHNlXG5cbmRlZiBTdHJpY3RGcm9udGllciAodCBMIDogTmF0KSAoZCA6IE5hdCDihpIgTmF0KSA6IFByb3AgOj1cbiAgICAo4oiDIG0gYiwgNCDiiaQgbSDiiKcgKGIgPSAwIOKIqCBiID0gMTEpIOKIpyBtICsgNSDiiaQgTCDiiKdcbiAgICAgIHdvcmRQcmVmaXggKGNvbHVtblN1bSBkIEwpIChtICsgNSkgPSBaZXJvR2FwQS50YXJnZXQgbSBiIOKIp1xuICAgICAg4oiDIGUgZiA6IE5hdCDihpIgTmF0LFxuICAgICAgICBDYW5vbmljYWwgKG9yYml0IDE5NiAodCAtIDEpKSBlIEwg4oinXG4gICAgICAgIERlY2ltYWxEaWdpdHMuY2FycnkgKGNvbHVtblN1bSBlIEwpIEwgPSAwIOKIp1xuICAgICAgICBDYW5vbmljYWwgKG9yYml0IDE5NiAodCAtIDIpKSBmIChMIC0gMSkg4oinXG4gICAgICAgIERlY2ltYWxEaWdpdHMuY2FycnkgKGNvbHVtblN1bSBmIChMIC0gMSkpIChMIC0gMSkgPSAxIOKIp1xuICAgICAgICBjb2x1bW5TdW0gZiAoTCAtIDEpIDAgPSAxNCDiiKdcbiAgICAgICAgKChiID0gMCDiiKdcbiAgICAgICAgICAgIHdvcmRQcmVmaXggKGNvbHVtblN1bSBlIEwpIChtICsgNSkgPSBaZXJvR2FwQS5zb3VyY2UgbSAxMCDiiKdcbiAgICAgICAgICAgIHdvcmRQcmVmaXggKGNvbHVtblN1bSBmIChMIC0gMSkpIChtICsgNSkg4oiIXG4gICAgICAgICAgICAgIEFTZWNvbmRaZXJvU3Vydml2b3JzLnJvd3NaZXJvU3Vydml2b3JzIG0g4oinXG4gICAgICAgICAgICAoKHdvcmRQcmVmaXggKGNvbHVtblN1bSBmIChMIC0gMSkpIChtICsgNSkgPVxuICAgICAgICAgICAgICAgIFplcm9HYXBBU2Vjb25kLmpvaW4gWzE0LDE0LDBdIG0gMCBbNSw1XSDiiKcgMiAqIG0gKyAxMyDiiaQgTCkg4oioXG4gICAgICAgICAgICAgKHdvcmRQcmVmaXggKGNvbHVtblN1bSBmIChMIC0gMSkpIChtICsgNSkgPVxuICAgICAgICAgICAgICAgIFplcm9HYXBBU2Vjb25kLmpvaW4gWzE0LDE0LDBdIG0gMCBbNSwxNF0g4oinIDIgKiBtICsgMTMg4omkIEwpIOKIqFxuICAgICAgICAgICAgICh3b3JkUHJlZml4IChjb2x1bW5TdW0gZiAoTCAtIDEpKSAobSArIDUpID1cbiAgICAgICAgICAgICAgICBaZXJvR2FwQVNlY29uZC5qb2luIFsxNCwxNCwwXSBtIDAgWzE0LDVdIOKIpyAyICogbSArIDEzIOKJpCBMKSDiiKhcbiAgICAgICAgICAgICAod29yZFByZWZpeCAoY29sdW1uU3VtIGYgKEwgLSAxKSkgKG0gKyA1KSA9XG4gICAgICAgICAgICAgICAgWmVyb0dhcEFTZWNvbmQuam9pbiBbMTQsMTQsMF0gbSAwIFsxNCwxNF0g4oinIDIgKiBtICsgMTMg4omkIEwpKSkg4oioXG4gICAgICAgICAoYiA9IDExIOKIp1xuICAgICAgICAgICAgd29yZFByZWZpeCAoY29sdW1uU3VtIGUgTCkgKG0gKyA1KSA9IFplcm9HYXBBLnNvdXJjZSBtIDE1IOKIp1xuICAgICAgICAgICAgd29yZFByZWZpeCAoY29sdW1uU3VtIGYgKEwgLSAxKSkgKG0gKyA1KSDiiIhcbiAgICAgICAgICAgICAgQVNlY29uZFplcm9TdXJ2aXZvcnMucm93c0VsZXZlblN1cnZpdm9ycyBtIOKIpyAyICogbSArIDEzIOKJpCBMKSkg4oinXG4gICAgICAgICgoYiA9IDAg4oinIDIgKiBtICsgOSDiiaQgTCkg4oioXG4gICAgICAgICAoYiA9IDExIOKIpyAyICogbSArIDEwIOKJpCBMKSkpIOKIqFxuICAgICjiiIMgbSwgNCDiiaQgbSDiiKcgbSArIDQg4omkIEwg4oinXG4gICAgICB3b3JkUHJlZml4IChjb2x1bW5TdW0gZCBMKSAobSArIDQpID0gWmVyb0dhcEIudGFyZ2V0IG0gMTEg4oinXG4gICAgICDiiIMgZSA6IE5hdCDihpIgTmF0LFxuICAgICAgICBDYW5vbmljYWwgKG9yYml0IDE5NiAodCAtIDEpKSBlIEwg4oinXG4gICAgICAgIERlY2ltYWxEaWdpdHMuY2FycnkgKGNvbHVtblN1bSBlIEwpIEwgPSAwIOKIp1xuICAgICAgICB3b3JkUHJlZml4IChjb2x1bW5TdW0gZSBMKSAobSArIDQpID0gWmVyb0dhcEIuc291cmNlIG0g4oinXG4gICAgICAgIDIgKiBtICsgOSDiiaQgTClcblxudGhlb3JlbSB1bmlmb3JtX2Zyb250aWVyX3N0cmljdF9CICh0IEwgOiBOYXQpIChkIDogTmF0IOKGkiBOYXQpXG4gICAgKGh0IDogMTA1IOKJpCB0KSAoaGNhbiA6IENhbm9uaWNhbCAob3JiaXQgMTk2IHQpIGQgTClcbiAgICAoaGZyb250IDogRmlyc3RIaXRVbmlmb3JtRnJvbnRpZXIuVW5pZm9ybUZyb250aWVyIHQgTCBkKSA6XG4gICAgU3RyaWN0RnJvbnRpZXIgdCBMIGQgOj0gYnlcbiAgdW5mb2xkIFN0cmljdEZyb250aWVyXG4gIHJjYXNlcyBoZnJvbnQgd2l0aCBoQSB8IGhCXG4gIMK3IGV4YWN0IE9yLmlubCBoQVxuICDCtyBvYnRhaW4g4p+obSxobSxoZml0LGhwcmVmaXgsZSxoZSxoY2UsaHNvdXJjZSxod2lkZeKfqSA6PSBoQlxuICAgIGhhdmUgaHN0cmljdCA6PVxuICAgICAgUDE5NlJlc2VhcmNoMTMuQk5vbmZ1bGxNaW5pbXVtV2lkdGguYWN0dWFsX25vbmZ1bGxfd2lkdGhfc3RyaWN0XG4gICAgICAgIHQgTCBtIDExIGQgaHQgaG0gaGNhbiAoT3IuaW5yIHJmbCkgaHdpZGUgaHByZWZpeFxuICAgIGV4YWN0IE9yLmluciDin6htLGhtLGhmaXQsaHByZWZpeCxlLGhlLGhjZSxoc291cmNlLGJ5IG9tZWdh4p+pXG5cbnRoZW9yZW0gYWN0dWFsX2ZpcnN0X2hpdF9vdmVyZmxvd19jb21iaW5lZF9mcm9udGllclxuICAgICh0IEwgOiBOYXQpIChkIDogTmF0IOKGkiBOYXQpXG4gICAgKGh0IDogMTA1IOKJpCB0KVxuICAgIChoY2FuIDogQ2Fub25pY2FsIChvcmJpdCAxOTYgdCkgZCBMKVxuICAgIChoYyA6IERlY2ltYWxEaWdpdHMuY2FycnkgKGNvbHVtblN1bSBkIEwpIEwgPSAxKVxuICAgIChoZmlyc3QgOiDiiIAgcywgcyDiiaQgdCDihpIgwqwgUGFsaW5kcm9tZSAob3JiaXQgMTk2IHMpKVxuICAgIChocGFsIDogUGFsaW5kcm9tZSAob3JiaXQgMTk2ICh0ICsgMSkpKSA6XG4gICAgU3RyaWN0RnJvbnRpZXIgdCBMIGQgOj0gYnlcbiAgZXhhY3QgdW5pZm9ybV9mcm9udGllcl9zdHJpY3RfQiB0IEwgZCBodCBoY2FuXG4gICAgKEZpcnN0SGl0VW5pZm9ybUZyb250aWVyLmFjdHVhbF9maXJzdF9oaXRfb3ZlcmZsb3dfdW5pZm9ybV9mcm9udGllclxuICAgICAgdCBMIGQgaHQgaGNhbiBoYyBoZmlyc3QgaHBhbClcblxudGhlb3JlbSBhY3R1YWxfZmlyc3RfaGl0X292ZXJmbG93X2NvbWJpbmVkX2Zyb250aWVyX2FsbF90aW1lc1xuICAgICh0IEwgOiBOYXQpIChkIDogTmF0IOKGkiBOYXQpXG4gICAgKGhjYW4gOiBDYW5vbmljYWwgKG9yYml0IDE5NiB0KSBkIEwpXG4gICAgKGhjIDogRGVjaW1hbERpZ2l0cy5jYXJyeSAoY29sdW1uU3VtIGQgTCkgTCA9IDEpXG4gICAgKGhmaXJzdCA6IOKIgCBzLCBzIOKJpCB0IOKGkiDCrCBQYWxpbmRyb21lIChvcmJpdCAxOTYgcykpXG4gICAgKGhwYWwgOiBQYWxpbmRyb21lIChvcmJpdCAxOTYgKHQgKyAxKSkpIDpcbiAgICBTdHJpY3RGcm9udGllciB0IEwgZCA6PSBieVxuICBleGFjdCBhY3R1YWxfZmlyc3RfaGl0X292ZXJmbG93X2NvbWJpbmVkX2Zyb250aWVyIHQgTCBkXG4gICAgKEZpcnN0SGl0Q2xvY2sxMDUucGFsaW5kcm9tZV9zdWNjZXNzb3JfbGF0ZSB0IGhwYWwpIGhjYW4gaGMgaGZpcnN0IGhwYWxcblxuI3ByaW50IGF4aW9tcyB1bmlmb3JtX2Zyb250aWVyX3N0cmljdF9CXG4jcHJpbnQgYXhpb21zIGFjdHVhbF9maXJzdF9oaXRfb3ZlcmZsb3dfY29tYmluZWRfZnJvbnRpZXJcbiNwcmludCBheGlvbXMgYWN0dWFsX2ZpcnN0X2hpdF9vdmVyZmxvd19jb21iaW5lZF9mcm9udGllcl9hbGxfdGltZXNcbmVuZCBEaXJlY3QxOTZPdmVyZmxvdy5GaXJzdEhpdENvbWJpbmVkRnJvbnRpZXJcbiJ9"))
ROOT=Path('/tmp/r58_ab_original_intake');META=ROOT/'original_metadata';META.mkdir(parents=True,exist_ok=True)
SHA=lambda b:hashlib.sha256(b).hexdigest()
def identity(b):
 return {'bytes':len(b),'sha256':SHA(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def preserve(path,b):
 path.parent.mkdir(parents=True,exist_ok=True)
 if path.exists(): assert path.read_bytes()==b,str(path)
 else:path.write_bytes(b)
 return dict(identity(b),local_path=str(path))
def imports(b):
 return [m for line in re.findall(r'^import\s+([^\n]+)',b.decode(),re.M) for m in line.split('--')[0].split()]
def axioms(b):
 return {n:[a.strip() for a in aa.split(',') if a.strip()] for n,aa in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",b.decode())}
def stage(s,b,n):
 assert s['exit']==0 and s['log_sha256']==SHA(b)
 return {'command':s['command'],'exit':0,'log':n,'log_identity':identity(b),'status':'ORIGINAL_SUCCESS_REUSED'}
A_PATH=ROOT/'A160_51655072609_original.zip'
if not A_PATH.exists():os.link('/tmp/r58_foundation_recovery/A160_original.zip',A_PATH)
A_SHA='f4b65f1bb46e87aae1b1f6cf597ce946bbbaefa435b60ad6fe77095836caaa33'
assert A_PATH.stat().st_size==26881878 and SHA(A_PATH.read_bytes())==A_SHA
A_LOCATOR={'kind':'original_github_actions_artifact','artifact_id':17797405469,'run_id':51655072609,'run_attempt':1,'source_commit':'614f8647ae17176217b39e77d8bf352e30c2a010','local_path':str(A_PATH),'bytes':26881878,'sha256':A_SHA}
with zipfile.ZipFile(A_PATH) as az:
 am=json.loads(az.read('manifest.json'));ledger=json.loads(az.read('kernel-replay-ok.json'));ar=json.loads(az.read('verification.json'));assert ar['status']=='passed'
 a_metadata={}
 for name in ['manifest.json','kernel-replay-ok.json','verification.json','native_replay_ledger_binding.json','project.registry.json']:
  a_metadata[name]=dict(preserve(META/('A160_'+name),az.read(name)),archive_member=name)
 a_rows={r['module']:r for r in am['modules']};canonical={}
 for name,row in a_rows.items():
  files={};im=[]
  for f in row['files']:
   b=az.read(f['path']);assert len(b)==f['bytes'] and SHA(b)==f['sha256']
   suffix=Path(f['path']).suffix;files[suffix]=dict(f,archive='A160',archive_member=f['path'])
   if suffix=='.lean':im=imports(b)
  canonical[name]={'module':name,'imports':row['imports'],'literal_imports':im,'source':files['.lean'],'object':files['.olean'],'original_trace':files['.trace'],'accepted_kernel_key':row['computed_kernel_key'],'A_current_gate_selected':row['selected_by_report'],'A_manifest_verification_status':row['verification_status']}
 for name,row in canonical.items():assert [d for d in row['literal_imports'] if d in canonical]==row['imports']
G_PATH=Path('/tmp/p196-r13-tenth-run51669520257/evidence/original_metadata/accepted_Gate12/direct196-e764-verification.json')
g_raw=(ROOT/'Gate12_original_verification.json').read_bytes();assert SHA(g_raw)=='1626ebe3911ec0ef2a2b30b351a4b8dc36375372e73b77d3c05214ffec7af840'
g=json.loads(g_raw);gkeys=g['phases']['kernel_replay']['accepted_module_keys'];g_identity=preserve(META/'Gate12_original_verification.json',g_raw);coverage=collections.Counter()
for name,row in canonical.items():
 key=row['accepted_kernel_key']
 if ledger.get(name)==key:
  row['acceptance']={'kind':'exact_original_native_ledger_entry','receipt':a_metadata['kernel-replay-ok.json'],'entry':name,'key':key};coverage['A160_original_ledger']+=1
 else:
  assert gkeys.get(name)==key and g['source_modules_sha256'].get(name)==row['source']['sha256']
  row['acceptance']={'kind':'exact_original_successful_kernel_replay_report_entry','receipt':g_identity,'entry':name,'key':key,'run_id':51576611785,'artifact_id':17762999876,'source_commit':g['source_commit']};coverage['Gate12_original_report']+=1
PACKAGE_SPECS=PARAM['specs'];custom={}
for short,spec in PACKAGE_SPECS.items():
 p=ROOT/'packages'/spec['file'];pb=p.read_bytes();assert len(pb)==spec['bytes'] and SHA(pb)==spec['sha256'] and identity(pb)['git_blob']==spec['git_blob'];spec['local_path']=str(p);name='P196Research13.'+short
 with tarfile.open(p,'r:gz') as t:
  def raw(member):return t.extractfile(member).read()
  def keep(member):return dict(preserve(ROOT/'original_B_evidence'/short/member,raw(member)),archive=short,archive_member=member)
  sn='lean/P196Research13/'+short+'.lean.txt';on='lean/P196Research13/'+short+'.olean';sb,ob=raw(sn),raw(on);assert SHA(sb)==spec['source_sha256'] and SHA(ob)==spec['object_sha256']
  row={'module':name,'imports':imports(sb),'literal_imports':imports(sb),'source':keep(sn),'object':keep(on),'original_trace':None,'native_ledger_entry':None,'receipt_kind':'original_isolated_compile_same_object_replay_imported_audit'}
  if short=='BNonfullSuffixNumeric':
   rn='verification/P196Research13.BNonfullSuffixNumeric.finite_rows2.verified.json';r=json.loads(raw(rn))
   assert r['source_sha256']==SHA(sb) and r['object_sha256_before']==r['object_sha256_after']==SHA(ob) and r['same_object'] and r['success'] and not r['audit_forbidden_names_present']
   names=['verification/P196Research13.BNonfullSuffixNumeric.finite_rows2.log','verification/P196Research13.BNonfullSuffixNumeric.finite_rows2.replay.log','verification/P196Research13.BNonfullSuffixNumeric.finite_rows2.audit.log']
   stages=[stage(r[k],raw(n),n) for k,n in zip(['compiler','replay','audit'],names)]
   audit_source='verification/P196Research13.BNonfullSuffixNumeric.finite_rows2.audit.lean.txt';audit_map=axioms(raw(names[-1]));assert set(audit_map)==set(r['audit_endpoints'])
   receipts=[keep(rn),keep('verification/P196Research13.BNonfullSuffixNumeric.finite_rows2.json')]
  elif short=='BNonfullSuffix':
   rn='verification/P196Research13.BNonfullSuffix.acceptance.json';crn='verification/P196Research13.BNonfullSuffix.attempt2.verification.json';r,cr=json.loads(raw(rn)),json.loads(raw(crn))
   assert r['source_sha256']==cr['source_sha256']==cr['source_sha256_after']==SHA(sb)
   assert r['object_sha256']==cr['object_sha256_before_replay']==cr['object_sha256_after_replay']==SHA(ob)
   assert r['source_and_object_unchanged_after_imported_audit'] and r['compile_and_replay_receipt_sha256']==SHA(raw(crn))
   names=['verification/P196Research13.BNonfullSuffix.attempt2.compile.log','verification/P196Research13.BNonfullSuffix.attempt2.kernel.log','verification/original_B_missing_replay_attempt3/adapter_imported_audit.log']
   stages=[stage(s,raw(n),n) for s,n in zip(cr['steps']+[r['imported_audit_step']],names)]
   audit_source='verification/original_B_missing_replay_attempt3/AdapterImportedAudit.lean.txt';audit_map=axioms(raw(names[-1]));assert audit_map=={name+'.good_no_suffix_terminal':r['axioms']}
   original_b=canonical['P196.Direct196Overflow.BTwoOverflowObstruction'];assert original_b['source']['sha256']==r['original_B_dependency_source_sha256'] and original_b['object']['sha256']==r['original_B_dependency_object_sha256']
   row['historical_original_B_pending_note']=r['original_B_dependency_gate_status'];row['current_original_B_exact_acceptance']=original_b['acceptance'];receipts=[keep(rn),keep(crn)]
  else:
   rn='verification/receipt.json';r=json.loads(raw(rn));bp=json.loads(raw('verification/pins.json'))
   assert SHA(raw(rn))=='5313491e5ad9501e33ef82a898b27a5bede9b296aa95ab563bcce9ed9c55d636'
   assert r['source_sha256']==r['source_sha256_after_compile']==bp['source_sha256']==SHA(sb)
   assert r['object_sha256_after_compile']==r['object_sha256_after_replay']==r['object_sha256_after_audit']==SHA(ob)
   assert r['same_object'] and r['pins_sha256']==SHA(raw('verification/pins.json'))
   assert r['dependency_proof_compilations']==r['dependency_replays']==0 and not r['ledger_created_or_modified'] and r['accepted_dependencies']==bp['dependencies']
   names=['verification/strict_compile.log','verification/same_object_replay.log','verification/imported_four_endpoint_audit.log'];stages=[stage(s,raw(n),n) for s,n in zip(r['steps'],names)];assert len(stages)==3
   audit_source='verification/ImportedAudit.lean.txt';audit_map=axioms(raw(names[-1]));assert {k:sorted(v) for k,v in audit_map.items()}=={k:sorted(v) for k,v in r['axioms'].items()}
   receipts=[keep(rn),keep('verification/pins.json'),keep('verification/intake.json')];b_receipt=r
  for endpoint,aa in audit_map.items():assert set(aa)<={'propext','Classical.choice','Quot.sound'}
  assert imports(raw(audit_source))==[name]
  for s in stages:
   if 'lean4checker' not in s['command'][0]:assert '-DwarningAsError=true' in s['command']
  row['original_stage_records']=stages;row['original_receipts']=receipts;row['original_logs']=[keep(n) for n in names];row['original_imported_audit_source']=keep(audit_source);row['original_endpoint_axioms']=audit_map;row['new_native_work']=False;custom[name]=row
assert len(bp['dependencies'])==143
for row in bp['dependencies']:
 a=canonical[row['module']];assert row['accepted_kernel_key']==a['accepted_kernel_key'] and row['imports']==a['imports']
 for f in row['files']:
  field={'.lean':'source','.olean':'object','.trace':'original_trace'}[Path(f['path']).suffix];assert all(a[field][k]==f[k] for k in ['path','bytes','sha256'])
 a['B3_original_accepted_dependency']={'receipt_sha256':'5313491e5ad9501e33ef82a898b27a5bede9b296aa95ab563bcce9ed9c55d636','evidence':row['evidence'],'key':row['accepted_kernel_key']}
for reused in b_receipt['reused_research_modules']:
 row=custom[reused['module']];assert reused['source_sha256']==row['source']['sha256'] and reused['object_sha256']==row['object']['sha256'] and reused['all_three_original_gates_reused'] and not reused['recompiled'] and not reused['replayed']
consumer_path=META/'FirstHitCombinedFrontier.lean.txt';cb=PARAM['consumer'].encode();preserve(consumer_path,cb);assert SHA(cb)=='bb11dbf5917c0a126337443be213525aebd3d2453ba25cc100ead0e39b07e7f0'
roots=imports(cb);assert roots==['P196.Direct196Overflow.FirstHitUniformFrontier','P196Research13.BNonfullMinimumWidth']
all_rows=dict(canonical,**custom);seen,active,order=set(),set(),[]
def visit(name):
 assert name in all_rows and name not in active
 if name in seen:return
 active.add(name)
 for dep in all_rows[name]['imports']:visit(dep)
 active.remove(name);seen.add(name);order.append(name)
for name in roots:visit(name)
assert len(seen)==162 and set(all_rows)-seen=={'P196.Direct196Overflow.FirstHitSharpAllTimes'}
result={
'schema':'serotine58-original-ab-import-compatibility-v1',
'status':'IDENTITIES_AND_ORIGINAL_ACCEPTANCE_BINDINGS_MATCH; COMBINED_CONSUMER_UNCOMPILED',
'repository':'taco-jpg/p196-algorithm',
'scope':'Read-only original evidence and import-closure comparison; no new theorem acceptance.',
'consumer':dict(identity(cb),source_commit='4551c5c72900371d797ffdad9cb0ab93e728e19d',repository_path='calculation/direct196_odd_overflow_5c8c/drafts/FirstHitCombinedFrontier.lean',local_source=str(consumer_path),imports=roots,pending_endpoint_count=3,native_execution_performed=False,source_ownership='original combined A/B author; unchanged'),
'canonical_archive':A_LOCATOR,'canonical_original_metadata':a_metadata,
'Gate12_original_report':dict(g_identity,source_cache_path=str(G_PATH),run_id=51576611785,artifact_id=17762999876,source_commit=g['source_commit'],original_requested_replay_count=81),
'custom_original_packages':PACKAGE_SPECS,
'summary':{'available_canonical_modules':160,'available_custom_modules':3,'exact_B3_canonical_overlap':143,'source_object_trace_import_key_conflicts':[],'all_480_canonical_archive_file_identities_match':True,'canonical_original_acceptance_coverage':dict(coverage),'reachable_total':162,'reachable_canonical':159,'reachable_custom':3,'missing_sources':[],'missing_objects':[],'unbound_acceptance_keys':[],'unused_available_module':'P196.Direct196Overflow.FirstHitSharpAllTimes','required_custom_namespaces':['P196Research13'],'new_compiles':0,'new_replays':0,'new_imported_audits':0,'protected_verifier_changes':False,'ledger_created_or_modified':False,'trace_created_or_modified':False,'ref_changes':False,'P196_proved_or_disproved':False},
'standalone_importer_contract':{'reference_commit':'e3e2d26a614222bb510bf600036c6e1b9884af94','controller_path':'research/ci/serotine58_original15/controller.py','controller_sha256':'b88bf320872fd82ceea0c16d04fc4de7041602a633e6d1c135c9283d6b998140','gate_utility_sha256':'3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9','accepted_objects':'Copied exact standalone .olean bytes; no Lake trace or native-ledger synthesis.','concrete_scope_gap':"The old dependency test d.startswith('P196.') excludes P196Research13. A combined intake must explicitly validate those three modules and their imports before claiming closure.",'controller_modified':False,'new_gate_drafted_or_launched':False},
'important_provenance_distinctions':['The A160 archive labels 147 unselected cache objects. Its report does not claim 160 fresh replays.','Exactly 91 original A160 ledger keys and 69 original Gate12 report keys bind the 160 canonical objects; no key was synthesized.','The historical Suffix receipt mentions a then-pending original B dependency replay. Its exact source/object is now independently bound in the common original canonical acceptance closure.','Custom B modules have original isolated receipts; they do not acquire canonical ledger entries or Lake traces through this comparison.','The frozen combined consumer remains uncompiled; compatibility alone is not theorem acceptance.'],
'dependency_order':order,'modules':[all_rows[name] for name in order]}
b=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
out=ROOT/'A_B_original_import_compatibility_manifest.json';out.write_bytes(b)
assert len(b)==420827 and SHA(b)=='1e8e13efec513fd182c408f66af9c43ca50262f105e4d801e18ad9dd1632ab92',(len(b),SHA(b))
sys.stdout.buffer.write(b)
