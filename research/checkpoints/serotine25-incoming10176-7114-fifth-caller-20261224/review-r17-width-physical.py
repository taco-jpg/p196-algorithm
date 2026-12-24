from pathlib import Path
import hashlib,json,re
root=Path("/tmp/p196-r25-recovery/repo/research/checkpoints/serotine25-incoming10176-7114-fifth-caller-20261224")
source=(root/'sources/Incoming10176SevenOneFourteenFifth.lean.txt').read_text()
audit=(root/'audits/Incoming10176SevenOneFourteenFifth.lean.txt').read_text()
fifth=(root/'intake/original-FifthChain7114.lean.txt').read_text()
fourth=Path("/tmp/p196-r25-recovery/repo/research/checkpoints/serotine25-incoming10176-7114-caller-20261224/intake/r89-original-fourth-chain.lean.txt").read_text()
checks=[]
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def ck(n,b):
 assert b,n
 checks.append(n)
def norm(s):return re.sub(r'\s+',' ',s).strip()
ck('exact caller source',sha(source)=='cc46fb6771998e12ba61c0577fdde0ea4572a49cf17852ed292670a4b7ae6690')
ck('exact full audit',sha(audit)=='899ff88f84ce118fb9f6f180944e0992fda0c55569e450c3fa186802cb093db6')
ck('exact original Fifth API source',sha(fifth)=='62e17aa6f80bd5ca8992b8230926a5c155d0862f89266f8634c7de16dd33db96')
ck('exact original Fourth API source',sha(fourth)=='fe6dc12cd0a417b8aac31143f0e7b43e47cf3ec5e3c219875e55d2a9eca8330b')
blocks=re.split(r'^example',audit,flags=re.M)[1:]
ck('two predicate audits plus two complete theorem audits',len(blocks)==4)
names=['canonical_after_four_7114_fifth_future1000','actual196_after_four_7114_fifth_future1000']
for name,block in zip(names,blocks[2:]):
 head=source.split('theorem '+name,1)[1].split(' := by',1)[0]
 aud=block.split(':=',1)[0]
 ck('complete header exact '+name,norm(head)==norm(aud))
 ck('original theorem applied in imported example '+name,name in block.split(':=',1)[1])
pred=source.split('def FifthCases (C Q : Nat → Nat) : Prop :=',1)[1].split('/--',1)[0]
physical=fifth.split('theorem physical_fifth_chain_correlations',1)[1].split(' := by',1)[0]
ret=physical[physical.index('    10 ≤ C 4 ∧'):]
ck('all five correlated fifth alternatives exactly equal original return',norm(pred)==norm(ret))
ck('original Fourth first field is same C high inlet','def FourthCorrelations (C D E F Q : Nat → Nat) (W : Nat) : Prop :=\n  carry C (W - 4) = 1 ∧' in fourth)
ck('width bound consumes same head and actual inlet','fourth_inlet_width C L0 hpC.2.1 hrows.1' in source)
ck('no width premise inserted in either public theorem',all('(hwidth' not in source.split('theorem '+n,1)[1].split(' := by',1)[0] for n in names))
ck('full original fourth product retained','exact ⟨hjoined, hwidth, hfifth⟩' in source)
ck('same original five canonical row arguments','d4 d3 d2 d1 d0 L4 L3 L2 L1 L0 h4 h3 h2 h1 h0' in source)
for equation in ['t-4+1 = t-3','t-3+1 = t-2','t-2+1 = t-1','t-1+1 = t']:
 ck('actual physical time '+equation,equation in source)
for edge in ['PhysicalStep C D L0 L0','PhysicalStep D E L0 L0','PhysicalStep E F L0 (L0+1)','PhysicalStep F Q (L0+1) (L0+1)']:
 ck('actual widths '+edge,edge in source)
ck('same classified C D E F Q caller','C D E F Q L0 (by omega) haC hCD hDE hEF hFQ hzC' in source)
ck('future set derived from actual fourth result','rcases hf.2.2.1 with h8 | h9 | h17 | h18' in source)
result={'status':'SOURCE_API_REVIEW_PASS','scope':'same physical width/inlet/producer binding plus exact two full intended types','source_sha256':sha(source),'source_bytes':len(source.encode()),'audit_sha256':sha(audit),'audit_bytes':len(audit.encode()),'original_fourth_api_sha256':sha(fourth),'original_fifth_api_sha256':sha(fifth),'checks':checks,'check_count':len(checks),'native_invocations':0,'strict_compile_passed':False,'official_replay_passed':False,'imported_type_audit_passed':False,'reviewer':'Serotine17 / GPT-6 Astra Pro','dependency_note':'The copied original Fifth62e17 API source is historical. Actual producer retry f5db must be accepted and bound before activating this caller; no old-source native acceptance is inferred. Raw592c caller remains separately uncompiled.'}
(root/'review-r17-width-physical.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
