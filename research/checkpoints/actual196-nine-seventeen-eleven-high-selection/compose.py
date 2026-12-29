import hashlib
import json
import pathlib
import re

HERE = pathlib.Path(__file__).resolve().parent
PARENT = HERE.parent/'917-selected/NineSeventeenElevenIncoming.lean'
source=PARENT.read_text()
parent_name='actual196_nine_seventeen_eleven_six_growing_history'
raw=re.search(r'^theorem '+parent_name+r'(.*?) := by',source,re.M|re.S).group(1)
assert len(raw.encode())==1008
addition=' ∧ p=1 ∧\n      wordPrefix (columnSum e K) 4=[18,17,3+9*b,3+9*c]'
typ=raw+addition
name='actual196_nine_seventeen_eleven_six_high_selection'
module='P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection'
header='''import P196.Actual196NongrowthAdjacency.NineSeventeenElevenIncoming
import P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion

/-! SOURCE_ONLY_UNCOMPILED. Both original parent sources remain native pending.
Every field of the917116 SAME growing predecessor is retained literally.
Only its existing high first bit is selected using the new all-time18,8 exclusion.
No actual occurrence, whole91711 exclusion, or closed return is asserted. -/
namespace P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open SevenColumn (OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
set_option autoImplicit false
set_option Elab.async false

'''
proof=''' := by
  obtain ⟨e,K,p,b,c,can,ad,width,room,hp,hb,hc,nwidth,join,grows,word,
    low1,low2,low3,low4,high1,high2,high3,tail,middle,center⟩ :=
    NineSeventeenElevenIncoming.actual196_nine_seventeen_eleven_six_growing_history
      k W d hW hcanon hprefix
  have selected : p=1 := by
    apply Classical.byContradiction
    intro notOne
    have zero : p=0 := by omega
    have head := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have second := congrArg (fun xs : List Nat => xs.getD 1 0) word
    have third := congrArg (fun xs : List Nat => xs.getD 2 0) word
    change columnSum e K 0=18 at head
    change columnSum e K 1=8+9*p at second
    change columnSum e K 2=3+9*b at third
    rw [zero] at second
    change columnSum e K 1=8 at second
    have forbidden : wordPrefix (columnSum e K) 3=[18,8,3+9*b] := by
      rw [prefix_three,head,second,third]
    exact EighteenEightSmallExclusion.actual_eighteen_eight_small_impossible
      (k-1) K b e hb can forbidden
  have highWord : wordPrefix (columnSum e K) 4=[18,17,3+9*b,3+9*c] := by
    simpa only [selected,Nat.reduceMul,Nat.reduceAdd] using word
  exact ⟨e,K,p,b,c,can,ad,width,room,hp,hb,hc,nwidth,join,grows,word,
    low1,low2,low3,low4,high1,high2,high3,tail,middle,center,selected,highWord⟩
'''
whole=header+'theorem '+name+typ+proof+'\nend '+module+'\n\n#print axioms '+module+'.'+name+'\n'
audit='''import P196.Actual196NongrowthAdjacency.NineSeventeenElevenHighSelection

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge SevenColumnProjection
open SevenColumn (OverflowTail)
set_option autoImplicit false
set_option Elab.async false

example'''+typ+' := by\n  exact '+module+'.'+name+' k W d hW hcanon hprefix\n\n#print axioms '+module+'.'+name+'\n'
def pin(b):return {'bytes':len(b),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest()}
(HERE/'NineSeventeenElevenHighSelection.lean').write_text(whole)
(HERE/'ImportedAudit.lean').write_text(audit)
api={'schema':'p196-source-api-bindings-v1','status':'SOURCE_ONLY_UNCOMPILED','module':module,'source':pin(whole.encode()),'audit':pin(audit.encode()),'endpoints':[{'name':module+'.'+name,'raw_type':typ,'callers':['k','W','d','hW','hcanon','hprefix']}],'parent_raw_type':raw,'parent_raw_type_pin':pin(raw.encode()),'parent_source':pin(source.encode()),'parent_complete_type_retained_literal_prefix':typ.startswith(raw),'appended_fields':addition,'pending_dependencies':['P196.Actual196NongrowthAdjacency.NineSeventeenElevenIncoming','P196.Actual196NongrowthAdjacency.EighteenEightSmallExclusion'],'native_invocations':0}
(HERE/'API_BINDINGS.json').write_text(json.dumps(api,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'source':api['source'],'audit':api['audit'],'full_type_bytes':len(typ.encode()),'parent_type_bytes':len(raw.encode())}))
