from pathlib import Path
import hashlib,json

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'publication'
def pin(b):
    if isinstance(b,str): b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def js(x): return json.dumps(x,indent=2)+'\n'
files=json.loads((OUT/'FILES.json').read_text())
refs=json.loads((OUT/'RECOVERED_REFERENCES.json').read_text())
prior=json.loads(refs['artifacts247']['text'])
known={p['git_blob']:{'checkpoint':247,'path':n,'pin':p} for n,p in prior['files'].items()}
for a in prior['aliases']:
    known.setdefault(a['pin']['git_blob'],{'checkpoint':a['checkpoint'],'path':a['path'],'pin':a['pin']})
aliases=[]
packages=[]
def add(path,text): files[path]=dict(pin(text),text=text)
def attach(path,p):
    p={k:p[k] for k in ('git_blob','bytes','sha256')}
    if p['git_blob'] in known:
        old=known[p['git_blob']]
        assert all(old['pin'][k]==p[k] for k in p)
        aliases.append({'requested_path':path,**old})
    else:
        files[path]=p
        known[p['git_blob']]={'checkpoint':248,'path':path,'pin':p}
for n,p in files.items(): known.setdefault(p['git_blob'],{'checkpoint':248,'path':n,'pin':{k:p[k] for k in ('git_blob','bytes','sha256')}})
for name in ('seventh_custody','three_return_custody','phase5_port_repair','return_three_stronger'):
    r=refs[name]; p=pin(r['text']); assert p['git_blob']==r['sha']
    idx=json.loads(r['text']); add(name+'/INDEX.json',r['text'])
    for f in idx['files']:
        attach(name+'/'+f['path'],f.get('pin',f))
    packages.append({'name':name,'index':p,'recorded_status':idx['status'],'remote_index_verified':True,'files':len(idx['files']),'completion':'Runtime reports complete remote custody' if name.endswith('custody') else 'SOURCE_ONLY_NATIVE_PENDING'})
add('history/CP247_PUBLICATION.json',refs['publication247']['text'])
add('coordination/ISSUE505_ROOT_SNAPSHOT.json',refs['issue_root_current']['text'])
state=json.loads(files['STATE.json']['text'])
state.update({'packages':packages,'ownership':{'Root':'Shared phase5 [7,10,3,0] obstruction and return-five continuation.','Frontier':'Shared phase11 profile; complementary phase5 fourth1 arm; x3/y13 actual attachment.','Semantic':'Return-seven late/early branch; no shared-port duplication.','Runtime':'Only first native runs and copy-only custody.'},'held':{'manager420':'Original three producers remain on hold, no replay.','product':'g115:370 INVOKED_OUTCOME_UNAVAILABLE; no physical or emptiness claim.'},'postfreeze_native':{'return_three_original':'Runtime reports cee038 and d7e1 accepted with 15 clean audits; custody metadata not yet remotely available at CP248 readback. Their author sources are retained in CP247.','six_ten_and_join':'775098 and c0e629 accepted; complete custody publication is being reconciled by Runtime.','return_seven':'Late original dc6a and first repair262c rejected; early f1eb accepted. Semantic owns current statement-preserving repair.'}})
add('STATE.json',js(state))
math='''# CP248: actual return-five restriction

P196 remains unresolved. All statements below retain the SAME capsB width rows=true, base in {0,80,160}, actual row family, and the stated width. A return row is exactly rows[((base+80)%240)]; words at different bases are not identified.

## Six accepted modules, 32 clean audits

| Module suffix | Source blob | Native seconds | Clean audits |
|---|---|---:|---:|
| Terminal9FiveThirteenAlgebra | 70f0cc1d959512b46d561ceeec768ff4fb80162d | 1.947977 | 6 |
| Terminal9FiveThirteenActual | 9e1db818ee424439c1840a3f8dbe45fb6e09925d | 1.103848 | 1 |
| Terminal5TenFourExcludedAlgebra | 3f398b19363d8510bf2292c11bbb13ebdc92c400 | 1.755273 | 10 |
| Terminal5TenFourExcludedActual | ebd32992b314f0d2cfc0991271218dd307f7815b | 5.388130 | 3 |
| Terminal0SixTenFiveAlgebra | 00bcedd74e0d60a5fc06a63dc127a21ec3a9e3ee | 8.014738 | 9 |
| Terminal0SixTenFiveActual | d6fe7d2d7a095b5d4b522ffcf3f06161e24f8b8e | 4.446974 | 3 |

The raw driver counter for TenFour Algebra is8 because it excludes two empty-axiom lines. Both empty audits are present in the saved stdout, making10 clean audits. No original receipt was changed. All exported audited proofs use only standard Lean foundations; no sorry, admit, or extra axiom occurs.

## New actual results

`Terminal9FiveThirteen.caps_phase9_513_excluded`: at width>=2, actual phase9.take2=[5,13] implies False. Exact actual transitions through phases10--13 conflict with the required heads at12 and13.

`Terminal5TenFourExcluded.caps_phase5_7104_excluded`: at width>=3, actual phase5.take3=[7,10,4] implies False. Each actual carry branch reaches an earlier head contradiction or the excluded phase9 [5,13]. Supporting actual theorems exclude phase8 [1,14,p] with p<=18 and phase9 [5,v] with v<=8.

`Terminal0SixTenFive.caps_base_1736105_phase3_cut4_zero`: at width>=5, actual base.take5=[17,3,6,10,5] and actual phase1 Hcut4=1 imply actual phase3 Hcut4=0. The alternate carry produces the excluded phase5 [7,10,4].

`caps_base_173610517_excluded`: at width>=6, actual base.take6=[17,3,6,10,5,17] implies False. The accepted high-sixth inlet theorem forces the phase1 carry. Three actual edges then give phase3 fifth=10+b, whose actual cut4 is1, contradicting the previous theorem.

`caps_phase76_12043_next_five_tighter`: at width>=7, actual phase76.take7=[1,2,0,4,3,w,z] and next fifth=5 imply next sixth in {9,15,16,18} and next-base phase3 Hcut4=0. This strengthens CP247's {9,15,16,17,18} cover and reuses its accepted width7 SeventhProfile. It does not close the entire fifth3 branch.

## Preserved failure and current work

Original37259c failed its first native invocation after1.898647s on a List-tail proof obligation. Corrected70f0cc preserves the mathematical statement; the original source and full receipt are retained separately. CP247's rejected seven-exclusion is not used: the correct accepted result is that actual phase5 [7,10,7] forces Hcut3=1.

The new shared phase5 [7,10,3,0] exclusion is a prospective Root obligation, not an established result. Frontier owns the fourth1 counterpart and the shared phase11 two-cell profile. These may combine with its x3/y13 attachment and Semantic's x7 work. Current source-only supplier packets are included with their exact status.
'''
add('MATHEMATICS.md',math)
cont='''# CP248 continuation

Parent: CP247 commit659b827b4bbf84a616dd5dfcf8f39ff33dc2565a. P196, ordinary196 entry, originalN12, and complete W20 Construction/cap contradiction remain unresolved.

Continue the actual phase76 fifth3 branch. Accepted CP246 already excludes its fifth4/fifth13 neighbors at width>=7; do not reprove those. CP248 excludes next fifth5/sixth17 and fixes next-base phase3 Hcut4=0. Reuse the six accepted modules under root/source and their exact saved native receipts.

Root now owns actual phase5.take4=[7,10,3,0]. The preliminary exact chain leads to incompatible phase11[1,1]; it still needs Lean source and native verification. Frontier owns shared phase11[1,v] restrictions and complementary phase5[7,10,3,1], plus x3/y13 attachment. Semantic owns x7. Do not duplicate these obligations. Relevant coordination is in Issue505, rolling Root comment8075880930 and Frontier comment8140576565.

All seven Root first-native attempts in this packet are completed. Six passed, one failed. Original compiler calls are never replayed. Runtime owns copying accepted objects and sealing source/receipt/object custody. It reports the original x3 pair accepted15 audits, current SixTen775098 accepted4 and early-join c0e629 accepted2; their complete remote custody is a later delta. Two already completed custody indexes are included here. Source-only stronger x3 and shared-port repair packets remain distinct from accepted results.

The functions V8 runtime was replaced during checkpoint preparation. Exact local receipts, current sources, current Issue505 body, and CP247 branch head were recovered. No mathematical query or native original was repeated. Durable preparation scripts and publication input are saved locally, with Git as the authoritative recovery boundary.

Held Manager420 TwoCellcf44, ThreeCellFinite1265, and ThreeCellActual792b stay on hold. Product g115:370 remains INVOKED_OUTCOME_UNAVAILABLE; no rerun or emptiness claim. No physical row witness, actual196 entry, or global closure follows from these necessary prefix restrictions.

After publishing, immediately resume the reserved mathematical work. Maintain the existing branch without force updates, preserve exact source/receipt bindings, and save another substantive remote checkpoint after about15--20 minutes or a major advance.
'''
add('CONTINUATION.md',cont)
pointer={'checkpoint':248,'directory':'research/checkpoints/494839-predecessor248','parent_commit':state['parent_commit'],'status':'P196_UNRESOLVED','entry':'CONTINUATION.md'}
add('POINTER.json',js(pointer))
for script in ('prepare_checkpoint.py','build_checkpoint.py'):
    add('tools/'+script,(ROOT/script).read_text())
manifest={'checkpoint':248,'prior_commit':state['parent_commit'],'files':{n:{k:p[k] for k in ('git_blob','bytes','sha256')} for n,p in files.items()},'aliases':aliases,'packages':packages}
add('ARTIFACTS.json',js(manifest))
(OUT/'FINAL_FILES.json').write_text(js(files))
(OUT/'STATE.json').write_text(js(state))
print(js({'owned':len(files),'aliases':len(aliases),'packages':len(packages),'root_modules':len(state['root_modules']),'clean_audits':state['clean_root_audits']}))
