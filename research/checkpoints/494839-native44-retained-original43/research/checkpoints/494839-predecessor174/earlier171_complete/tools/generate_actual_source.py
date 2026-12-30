"""Pure assembly of the actual consumer for the saved preimage171 closure."""
from pathlib import Path
import json,hashlib
ROOT=Path('/dev/shm/semantic_preimage171_earlier_closure')
NS='W20ScalarT240.Terminal22Preimage171Earlier'
SOURCE=ROOT/'generated/source/P196/W20ScalarT240'
def pin(t):
 b=t.encode() if isinstance(t,str) else t
 return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
parts=[]
parts.append("""import P196.W20ScalarT240.Terminal22Preimage171EarlierFinite
import P196.W20ScalarT240.Terminal22Preimage171EarlierSupport
import P196.W20ScalarT240.PersistentColumnActualGuards

namespace W20ScalarT240.Terminal22Preimage171Earlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport ActualPrefixForward
open ActualPrefixGuardedForward PrefixTreeMembership PrefixTreeForest
open PrefixTreeMixedDepth PrefixTreeThreeDepth
open ThreeColumnFiveRowCarrySupport Terminal22Selected220IncomingCover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- A gated forest step uses the actual inward carry of this source row. -/
theorem caps_forced_one_forward_mem
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs : s≤52) (k : Nat) (hk0 : 0<k) (hkw : k≤width)
    (required : Nat) (srcs : List (List Nat)) (dst : Forest)
    (hsrc : (rows.getD (b+s) []).take k∈srcs)
    (hgate : gateOne required ((rows.getD (b+s) []).take k)
      (highCarry (b+s) (rows.getD (b+s) []) k)=true)
    (hguard : oneGuard (s+1)
      ((rows.getD (b+(s+1)) []).take (k-advance s))=true)
    (hstep : forcedOneStepClaim s required srcs dst) :
    (rows.getD (b+(s+1)) []).take (k-advance s)∈forestMembers dst := by
  apply caps_guarded_forward_mem width rows hc b hb s hs k hk0 hkw
    srcs (forestMembers dst) (gateOne required) (oneGuard (s+1))
    hsrc hgate hguard
  intro eta
  apply List.all_eq_true.mpr
  intro q hq
  simp only [decide_eq_true_eq]
  intro hgate' he hg
  have certificate := of_decide_eq_true (List.all_eq_true.mp (hstep eta) q hq)
  exact forest_contains_mem _ dst (certificate hgate' he hg)

/-- The longer row projects its own output; no separately chosen shorter
inlet is introduced by the one/two destination disjunction. -/
theorem caps_forced_two_forward_mem
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs : s≤52) (k : Nat) (hk0 : 0<k) (hkw : k≤width)
    (required : Nat) (srcs : List (List Nat)) (oneDst twoDst : Forest)
    (hsrc : (rows.getD (b+s) []).take k∈srcs)
    (hgate : gateTwo required ((rows.getD (b+s) []).take k)
      (highCarry (b+s) (rows.getD (b+s) []) k)=true)
    (hguard : oneGuard (s+1)
      ((rows.getD (b+(s+1)) []).take ((k-advance s)-1))=true)
    (hstep : forcedTwoStepClaim s required srcs oneDst twoDst) :
    (rows.getD (b+(s+1)) []).take ((k-advance s)-1)∈forestMembers oneDst ∨
      (rows.getD (b+(s+1)) []).take (k-advance s)∈forestMembers twoDst := by
  let src := (rows.getD (b+s) []).take k
  let dst := (rows.getD (b+(s+1)) []).take (k-advance s)
  let inward := highCarry (b+s) (rows.getD (b+s) []) k
  have he : partialEdgeB s src dst inward=true :=
    caps_window_partial_edge width rows hc b hb s hs k hk0 hkw
  have hf := ActualPrefixForward.partial_edge_forward s src dst inward he
  let eta : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩
  have certificate := of_decide_eq_true (List.all_eq_true.mp (hstep eta) src hsrc)
  change gateTwo required src inward=true →
    partialEdgeB s src ((partialRaw s src inward).drop (advance s)) inward=true →
    oneGuard (s+1) (trimLast ((partialRaw s src inward).drop (advance s)))=true →
    (forestContains (trimLast ((partialRaw s src inward).drop (advance s))) oneDst ||
      forestContains ((partialRaw s src inward).drop (advance s)) twoDst)=true at certificate
  rw [←hf.2] at certificate
  have ht : b+(s+1)<240 := by
    rcases hb with rfl | rfl | rfl <;> omega
  have hlen : (rows.getD (b+(s+1)) []).length=width :=
    (caps_head_data width rows hc (b+(s+1)) ht).source_length
  have htrim : trimLast dst=(rows.getD (b+(s+1)) []).take ((k-advance s)-1) :=
    trim_take_eq _ _ (by rw [hlen]; omega)
  have htrimGuard : oneGuard (s+1) (trimLast dst)=true := by
    simpa only [htrim] using hguard
  have hEither := certificate hgate he htrimGuard
  cases hOne : forestContains (trimLast dst) oneDst with
  | false =>
      have hTwo : forestContains dst twoDst=true := by
        simpa only [hOne,Bool.false_or] using hEither
      exact Or.inr (forest_contains_mem _ twoDst hTwo)
  | true =>
      have membership := forest_contains_mem _ oneDst hOne
      exact Or.inl (by simpa only [htrim] using membership)

/-- The four earlier-negative choices are exactly the equal phase23/24
depth12 carries. CaseFacts and every later guard concern the same rows/base. -/
theorem caps_preimage171_earlier_codes_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)
    (hcase : CaseFacts rows b (0 : Fin 4))
    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])
    (h36 : (rows.getD (b+36) []).getD 4 0=13) :
    highCarry (b+23) (rows.getD (b+23) []) 12 ≠
      highCarry (b+24) (rows.getD (b+24) []) 12 := by
  let Q (s : Nat) := rows.getD (b+s) []
  have guards := PersistentColumnActualGuards.caps_persistent_one_column_guards
    width rows hc b hb (by omega) h27 h36
""")
parts.append('  rcases guards with ⟨'+','.join('g'+str(s) for s in range(23,54))+'⟩\n')
parts.append("""  have impossible : (Q 25).take 12∈oneAt25 ∨ (Q 25).take 13∈twoAt25 → False := by
    intro m25
""")
# These depths are the exact existing 31 guard-bundle types.
depth={22:13,23:13,24:13}
for s0,s1,k in [(25,28,12),(29,32,11),(33,36,10),(37,40,9),(41,44,8),(45,48,7),(49,52,6),(53,53,5)]:
 for s in range(s0,s1+1):depth[s]=k
for s in range(25,53):
 t=s+1;k=depth[s];kt=depth[t]
 parts.append('    have m'+str(t)+' : (Q '+str(t)+').take '+str(kt)+'∈oneAt'+str(t)+' ∨\n      (Q '+str(t)+').take '+str(kt+1)+'∈twoAt'+str(t)+' := by\n')
 parts.append('      rcases m'+str(s)+' with hOne | hTwo\n')
 parts.append('      · exact Or.inl (caps_forest_forward_mem width rows hc b hb '+str(s)+' (by decide)\n')
 parts.append('          '+str(k)+' (by decide) (by omega) oneAt'+str(s)+' oneTree'+str(t)+' (oneGuard '+str(t)+')\n')
 parts.append('          hOne g'+str(t)+' oneStep'+str(s)+')\n')
 parts.append('      · exact caps_projected_forests_forward_mem width rows hc b hb '+str(s)+' (by decide)\n')
 parts.append('          '+str(k+1)+' (by decide) (by omega) twoAt'+str(s)+' oneTree'+str(t)+' twoTree'+str(t)+'\n')
 parts.append('          (oneGuard '+str(t)+') hTwo g'+str(t)+' twoStep'+str(s)+'\n')
parts.append("""    rcases m53 with hOne | hTwo
    · simpa only [empty_one_53,List.not_mem_nil] using hOne
    · simpa only [empty_two_53,List.not_mem_nil] using hTwo
  have facts22 := caps_three_column_row_facts width rows hc b hb 22 (by decide) 12 hw15
  have facts23 := caps_three_column_row_facts width rows hc b hb 23 (by decide) 12 hw15
  have bound22 := facts22.projected_le
  have bound23 := facts23.projected_le
  rw [←facts22.projected_eq] at bound22
  rw [←facts23.projected_eq] at bound23
  have carry22 : highCarry (b+22) (Q 22) 12=0 ∨
      highCarry (b+22) (Q 22) 12=1 := by omega
  intro equal
  have carry23 : highCarry (b+23) (Q 23) 12=0 ∨
      highCarry (b+23) (Q 23) 12=1 := by omega
  rcases carry23 with h23 | h23
  · have h24 : highCarry (b+24) (Q 24) 12=0 := by omega
    have prefix22 : (Q 22).take 12=seed22 := hcase.2.2.2
    let x : Fin 19 := ⟨(Q 22).getD 12 0,Nat.lt_succ_of_le facts22.first_le⟩
    have prefix13 : (Q 22).take 13=seed22++[x.val] := by
      have crop := congrArg (List.take 13) facts22.prefix_eq
      rw [List.take_take,prefix22] at crop
      exact crop
    rcases carry22 with h22 | h22
""")
for code,seedname in [(0,'zero'),(1,'one')]:
 parts.append('    · have m22 : (Q 22).take 13∈forcedOne22_'+str(code)+'At := by\n')
 parts.append('        rw [prefix13]\n        exact forest_contains_mem _ _ (seed_one_'+seedname+' x)\n')
 for s,src,req,dst,kout in [(22,'forcedOne22_'+str(code)+'At',code,'forcedOne23_0',13),(23,'forcedOne23_0At',0,'forcedOne24_0',13),(24,'forcedOne24_0At',0,'one',12)]:
  t=s+1;dsttree=dst+'Tree' if dst!='one' else 'oneTree25';dstat=dst+'At' if dst!='one' else 'oneAt25'
  stname=('forcedOne22_'+str(code) if s==22 else 'forcedOne'+str(s)+'_0')+'Step'
  parts.append('      have m'+str(t)+' : (Q '+str(t)+').take '+str(kout)+'∈'+dstat+' :=\n')
  parts.append('        caps_forced_one_forward_mem width rows hc b hb '+str(s)+' (by decide)\n')
  parts.append('          13 (by decide) (by omega) '+str(req)+' '+src+' '+dsttree+' m'+str(s)+'\n')
  parts.append('          (caps_gate_one width rows hc b hb '+str(s)+' (by decide) hw15 '+str(req)+' h'+str(s)+')\n')
  parts.append('          g'+str(t)+' '+stname+'\n')
 parts.append('      exact impossible (Or.inl m25)\n')
parts.append("""  · have h24 : highCarry (b+24) (Q 24) 12=1 := by omega
    rcases carry22 with h22 | h22
""")
for code,cover in [(6,'six'),(7,'seven')]:
 parts.append('    · have m22 : (Q 22).take 13∈oneAt22 ∨ (Q 22).take 14∈forcedTwo22_'+str(code)+'At :=\n')
 parts.append('        caps_initial_pair_cover width rows hc b hb hw15 hcase\n')
 parts.append('          oneAt22 forcedTwo22_'+str(code)+'At seed_pair_membership_'+cover+'\n')
 for s in [22,23,24]:
  t=s+1;k=depth[s];kt=depth[t];req=code%2 if s==22 else 1
  src='forcedTwo22_'+str(code)+'At' if s==22 else 'forcedTwo'+str(s)+'_'+('3' if s==23 else '1')+'At'
  dst='forcedTwo'+str(t)+'_'+('3' if t==23 else '1') if s<24 else 'two'
  dsttree=dst+'Tree' if s<24 else 'twoTree25';dstat=dst+'At' if s<24 else 'twoAt25'
  stname=src[:-2]+'Step'
  parts.append('      have m'+str(t)+' : (Q '+str(t)+').take '+str(kt)+'∈oneAt'+str(t)+' ∨\n        (Q '+str(t)+').take '+str(kt+1)+'∈'+dstat+' := by\n')
  parts.append('        rcases m'+str(s)+' with hOne | hTwo\n')
  parts.append('        · exact Or.inl (caps_forest_forward_mem width rows hc b hb '+str(s)+' (by decide)\n')
  parts.append('            13 (by decide) (by omega) oneAt'+str(s)+' oneTree'+str(t)+' (oneGuard '+str(t)+')\n')
  parts.append('            hOne g'+str(t)+' oneStep'+str(s)+')\n')
  parts.append('        · exact caps_forced_two_forward_mem width rows hc b hb '+str(s)+' (by decide)\n')
  parts.append('            14 (by decide) (by omega) '+str(req)+' '+src+' oneTree'+str(t)+' '+dsttree+' hTwo\n')
  parts.append('            (caps_gate_two width rows hc b hb '+str(s)+' (by decide) hw15 '+str(req)+' h'+str(s)+')\n')
  parts.append('            g'+str(t)+' '+stname+'\n')
 parts.append('      exact impossible m25\n')
parts.append("""
#print axioms caps_forced_one_forward_mem
#print axioms caps_forced_two_forward_mem
#print axioms caps_preimage171_earlier_codes_excluded
end W20ScalarT240.Terminal22Preimage171Earlier
""")
text=''.join(parts)
path=SOURCE/'Terminal22Preimage171EarlierActual.lean.txt'
path.write_text(text)
(ROOT/'generated/ACTUAL_ASSEMBLY.json').write_text(json.dumps({
 'schema':'p196-preimage171-earlier-actual-assembly-v1','source':pin(text),
 'generator':pin(Path(__file__).read_bytes()),'parts':[{'index':i,'text':p,'pin':pin(p)} for i,p in enumerate(parts)],
 'scope':'Same actual caps rows/base, width15, CaseFacts0, phase27 and phase36 guards.',
 'claim':'The same actual depth12 carries at phases23 and24 are unequal.',
 'status':'SOURCE_ONLY_NOT_INVOKED','new_queries':0,'native_invocations':0},indent=2)+'\n')
print(json.dumps({'source':pin(text),'bytes':len(text.encode()),'parts':len(parts)},indent=2))

