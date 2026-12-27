from pathlib import Path
import json, hashlib, re
W=Path('/home/agent/uniform_eight49_high_ninth_model_0001')
OLD=Path('/home/agent/uniform_eight49_next_source_0001/packet/draft/OuterElevenTenEightFourNineNext.lean.txt')
P=W/'source_packet';P.mkdir(exist_ok=True)
text=OLD.read_text();name='OuterElevenTenEightFourNineSeventeen'
module='P196.Actual196NongrowthAdjacency.'+name
theorem='actual196_0001000_ten_eight_four_nine_seventeen';endpoint=module+'.'+theorem
spans=[]
def reuse(label,start,end):
 s=text[text.index(start):text.index(end,text.index(start))]
 spans.append({'label':label,'original_source_commit':'c2da06e98eeb635d6d8e996296760785c8999696',
 'original_source_sha256':hashlib.sha256(OLD.read_bytes()).hexdigest(),'start':start,'end_before':end,
 'bytes':len(s.encode()),'sha256':hashlib.sha256(s.encode()).hexdigest(),'text':s})
 return s
defs=reuse('Ten record and nongrowing arithmetic only','private structure Ten','private def gTen')
qmodel=reuse('original three nongrowing model','private def qModel','private def terminalModel')
bridges=reuse('actual low/high carry and nongrowing Ten bridge','private theorem lowTen_actual','private theorem gTen_actual')
incoming=reuse('same-history eight-prefix extraction and incoming FourNine proof','private theorem first_eight_coordinates','private theorem physical_next_support')
header='''import P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

/-! SOURCE_ONLY_UNCOMPILED.
New SAME-history exclusion on the Eight branch U7=4,U8=9,U9=17.
The SAME growing A -> P -> U history forces A9 in {3,12}, P10>=2 and U10>=11.
Its actual high cut is carry U (L-10)=1. Three actual nongrowing edges then
force Q6=10 and 1<=Q9<=4, excluding Q6=9 and Q9=0 on this branch.
Only accepted EightContinuation is imported. Copied transport proofs are new
source here; source-reviewed FourNineNext is not an accepted dependency.
No finite prefix is asserted to be a word or reachable actual196 state.
-/
namespace '''+module+'''

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport
open P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

'''
oldpublic=text.split('theorem actual196_0001000_ten_eight_four_nine_next',1)[1]
telescope=oldpublic.split(' :\n    columnSum',1)[0]+' :'
conclusion='''
    columnSum d L 4 = 9 → columnSum d L 5 = 8 →
    columnSum d L 7 = 4 → columnSum d L 8 = 9 → columnSum d L 9 = 17 →
      11 ≤ columnSum d L 10 ∧ carry (columnSum d L) (L - 10) = 1 ∧
      Q (columnSum d L) L 6 = 10 ∧
      1 ≤ Q (columnSum d L) L 9 ∧ Q (columnSum d L) L 9 ≤ 4'''
start=text.index('  have hContinuation :=',text.index('theorem actual196_0001000_ten_eight_four_nine_next'))
end=text.index('      have hIncoming :=',start);prefix=text[start:end]
spans.append({'label':'exact accepted-history call, branch split and SAME witness/prefix extraction','bytes':len(prefix.encode()),'sha256':hashlib.sha256(prefix.encode()).hexdigest(),'text':prefix})
start=text.index('      have hres :=',end);end=text.index('      have hU : Admissible',start);residual=text[start:end]
spans.append({'label':'exact actual residual transport to U0,U1,U2','bytes':len(residual.encode()),'sha256':hashlib.sha256(residual.encode()).hexdigest(),'text':residual})
body=''' := by
  intro hUfour hUfive hUseven hUeight hUnine
'''+prefix+'''      have hIncoming := same_incoming_seventeen_lower
        (columnSum a V) (columnSum p W) (columnSum d L) V W
        hAad hPad hVfifteen hWV hGrowA hGrowP
        hA0 hA1 hA2 hA3 hA4 hA5 hA6 hA7 hP0 hP1 hP2 hP3 hP4 hP5 hP6 hP7
        hAP hPU hUeight hUnine
      have hU10 : 11 ≤ columnSum d L 10 := hIncoming.2.2
'''+residual+'''      have hU : Admissible L (columnSum d L) :=
        NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan
      have hLeleven : 11 ≤ L := by omega
      have hForward := physical_seventeen_cut (columnSum d L) L hU hLeleven hcU hcT hcR
        hUzero hUone hUtwo hUthree hUfour hUfive hUsix hUseven hUeight hUnine hU10
      exact ⟨hU10,hForward⟩
    · have hcontr : (8 : Nat) = 9 := hUfive.symm.trans hNine.1
      exact False.elim ((by decide : (8 : Nat) ≠ 9) hcontr)
'''
source=header+defs+qmodel+bridges+incoming+(W/'new_proofs.lean.txt').read_text()+'\n\ntheorem '+theorem+telescope+conclusion+body+'\n#print axioms '+theorem+'\n\nend '+module+'\n'
audit='''import '''+module+'''

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

set_option autoImplicit false
set_option pp.universes false
set_option pp.explicit false

example'''+telescope+conclusion+' := by\n  exact '+endpoint+'\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n\n#check '+endpoint+'\n#print axioms '+endpoint+'\n'
def bind(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,v):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True)
 if isinstance(v,(dict,list)):v=json.dumps(v,indent=2,ensure_ascii=False)+'\n'
 p.write_text(v);p.chmod(0o644)
write('draft/'+name+'.lean.txt',source);write('FullTypeAudit.lean.txt',audit)
write('EXACT_REUSED_SPANS.json',{'schema':1,'original_source':str(OLD),'original_commit':'c2da06e98eeb635d6d8e996296760785c8999696','spans':spans,'qualification':'Source-proof text reuse; only accepted EightContinuation is imported.'})
write('ENDPOINTS.json',{'schema':1,'module':module,'endpoint':endpoint,'binders':17,'premises':14,'literal_type':telescope+conclusion,'source':bind(source.encode()),'audit':bind(audit.encode()),'exact_source_scope':{'new_modules':1,'endpoints':1},'additional_public_assumptions':0,'conditional_branch':{'U4':9,'U5':8,'U7':4,'U8':9,'U9':17},'conclusion':'11<=U10, actual carry U(L-10)=1, Q6=10, 1<=Q9<=4','asserts_actual_prefix_realizability':False})
write('SOURCE_STATUS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source_review':None,'source_compile':None,'official_replay':None,'full_type_audit':None,'imports_only_accepted_Eight':True,'accepted_input_count':42,'pending_input_count':0,'new_object':None,'native_acceptance':False,'separate_bounded_data_model_freeze':'c96387bf5d35e8bfb791b9b441590f8c1202be02','no_repeated_old_diagnostic':True})
write('PROOF_COMPOSITION.json',{'schema':1,'steps':[
 'Accepted Eight supplies SAME canonical A(t-2), P(t-1), U(t), two growing edges and exact eight-coordinate prefixes.',
 'Copied incoming_four_nine yields A8 in {6,15}, P8=8; U9=17 yields SAME P9=9 and carry P(W-10)=0.',
 'New 76-case scalar normalization of the actual A9 emission forces A9 in {3,12}.',
 'Actual A->P column10 emission has delayed term at least2, hence P10>=2.',
 'Actual P high-cut equation and P->U column10 emission force U10>=11.',
 'Actual U high-cut equation with U10<=18 and bit bound forces carry U(L-10)=1.',
 'Three SAME nongrowing rows use the exact Ten bridge. Four closed Nat cases yield Q6=10 and 1<=Q9<=4.'
 ],'no_new_width_or_age_premise':True,'width_derived_from_same_grand_prefix':'V>=15; W=V+1; L=W+1','native_calls':0,'provider_acquisitions':0,'ref_actions':0})
assert source.count('theorem '+theorem)==1
assert source.split('theorem '+theorem,1)[1].split(' := by',1)[0]==audit.split('\nexample',1)[1].split(' :=',1)[0]
assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',source)
for r in spans:assert r['text'] in source
print(json.dumps({'source':bind(source.encode()),'audit':bind(audit.encode()),'new_private_theorems':7,'exact_reused_spans':len(spans)},indent=2))
