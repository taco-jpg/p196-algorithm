from pathlib import Path
import json, hashlib

ROOT=Path('/workspace/scratch/494839441414/semantic_terminal79_preparation')
DEST=ROOT/'source/P196/W20ScalarT240'
DEST.mkdir(parents=True,exist_ok=True)
guards='''import P196.W20ScalarT240.ActualPrefixLateForward
import P196.W20ScalarT240.HeadDomains

namespace W20ScalarT240.Terminal65FourPrefixThrough79
open ExceptionalPrefix PrefixTreeMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def headGuard (s : Nat) (q : List Nat) : Bool :=
  decide (q.getD 0 0 ∈ headDomain s)

def universe65 : List (List Nat) :=
  (List.range 19).flatMap fun x =>
    (List.range 19).flatMap fun y =>
      (List.range 19).map fun z => [5,x,y,z]

theorem seed_mem (x y z : Nat) (hx : x≤18) (hy : y≤18) (hz : z≤18) :
    [5,x,y,z] ∈ universe65 := by
  apply List.mem_flatMap.mpr
  refine ⟨x,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨y,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨z,List.mem_range.mpr (by omega),rfl⟩

/-- The existing unconditional head theorem is used at the actual row b+s.
The three physical laps are not identified. No outgoing79 edge is traversed. -/
theorem caps_actual_head_guard79
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (s : Nat) (hs : s≤79) (k : Nat) (hk : 0<k) :
    headGuard s ((rows.getD (b+s) []).take k)=true := by
  have ht : b+s<240 := by
    rcases hb with rfl | rfl | rfl <;> omega
  have hd := caps_head_domain width rows hc (b+s) ht
  have h80 : (b+s)%80=s%80 := by
    rcases hb with rfl | rfl | rfl <;> omega
  have h8 : (b+s)%8=s%8 := by
    rcases hb with rfl | rfl | rfl <;> omega
  have hcut : cut (b+s)%20=cut s%20 := by
    unfold cut
    rcases hb with rfl | rfl | rfl <;> omega
  have hoff : headDomain (b+s)=headDomain s := by
    simp only [headDomain,leftRow,h80,h8,hcut]
  rw [hoff] at hd
  change (rows.getD (b+s) []).getD 0 0∈headDomain s at hd
  simpa only [headGuard,decide_eq_true_eq,List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt hk] using hd

/-- The complete phase65 four-prefix universe follows from caps and width4.
No previously visited terminal list, N12, or middle-profile premise occurs. -/
theorem caps_phase65_universe_mem
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw4 : 4≤width) :
    (rows.getD (b+65) []).take 4 ∈ universe65 := by
  let Q := rows.getD (b+65) []
  have ht : b+65<240 := by
    rcases hb with rfl | rfl | rfl <;> omega
  have hlen : Q.length=width := (caps_head_data width rows hc (b+65) ht).source_length
  have hfour : Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
    rewrite [Terminal20ThreeFiveFourteenLowCoreSupport.take_succ_getD Q 3 (by omega),
      Terminal20ThreeFiveFourteenLowCoreSupport.three_prefix Q (by omega)]
    rfl
  have hg := caps_actual_head_guard79 width rows hc b hb 65 (by decide) 4 (by decide)
  have hm : (Q.take 4).getD 0 0 ∈ headDomain 65 := of_decide_eq_true hg
  have hdomain : headDomain 65=[5] := by decide
  have hhead : Q.getD 0 0=5 := by
    have h := hm
    simp only [hdomain,List.mem_singleton] at h
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 0<4)] using h
  rewrite [hhead] at hfour
  have he := ActualPrefixLateForward.caps_window_partial_edge78
    width rows hc b hb 65 (by decide) 4 (by decide) hw4
  have hbound := Terminal20ThreeFiveFourteenLowCoreSupport.partial_bounds 65 _ _ _ he
  have hx : Q.getD 1 0≤18 := hbound.1 _ (by simp [hfour])
  have hy : Q.getD 2 0≤18 := hbound.1 _ (by simp [hfour])
  have hz : Q.getD 3 0≤18 := hbound.1 _ (by simp [hfour])
  change Q.take 4∈universe65
  simpa only [hfour] using seed_mem (Q.getD 1 0) (Q.getD 2 0) (Q.getD 3 0) hx hy hz

#print axioms seed_mem
#print axioms caps_actual_head_guard79
#print axioms caps_phase65_universe_mem
end W20ScalarT240.Terminal65FourPrefixThrough79
'''
consumer='''import P196.W20ScalarT240.Terminal65FourPrefixThrough79Guards

namespace W20ScalarT240.Terminal65FourPrefixThrough79
open ExceptionalPrefix PrefixTreeMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- A completed negative finite certificate is consumed along the SAME actual
rows and omitted-suffix carries. The certificate ends before outgoing79. -/
theorem caps_negative_tree_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw4 : 4≤width)
    (deadTree : Nat → PrefixTree)
    (hstep : ∀ s : Nat, 65≤s → s≤78 →
      treeStepClaim s (members (deadTree s)) (deadTree (s+1)) (headGuard (s+1)))
    (h79 : members (deadTree 79)=[]) :
    (rows.getD (b+65) []).take 4 ∉ members (deadTree 65) := by
  intro initial
  let Q (s : Nat) := rows.getD (b+s) []
  have at65_actual : (Q 65).take 4∈members (deadTree 65) := initial
'''
for s in range(65,79):
    k=4-(s-65)//4
    nxt=4-(s+1-65)//4
    consumer+=f'''  have at{s+1}_actual : (Q {s+1}).take {nxt}∈members (deadTree {s+1}) := by
    exact ActualPrefixLateForward.caps_tree_forward_mem78 width rows hc b hb
      {s} (by decide) (by decide) {k} (by decide) (by omega)
      (members (deadTree {s})) (deadTree {s+1}) (headGuard {s+1}) at{s}_actual
      (caps_actual_head_guard79 width rows hc b hb {s+1} (by decide) {nxt} (by decide))
      (hstep {s} (by decide) (by decide))
'''
consumer+='''  simpa only [h79,List.not_mem_nil] using at79_actual

/-- Finite coverage of every bounded phase65 prefix yields a necessary actual
survivor restriction. The finite coverage and steps are explicit certificate
inputs until the separate finite source set is generated and verified. -/
theorem caps_phase65_four_prefix_survives
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw4 : 4≤width)
    (deadTree : Nat → PrefixTree) (live65 : List (List Nat))
    (hcover : ∀ q : List Nat, q∈universe65 → q∈members (deadTree 65) ∨ q∈live65)
    (hstep : ∀ s : Nat, 65≤s → s≤78 →
      treeStepClaim s (members (deadTree s)) (deadTree (s+1)) (headGuard (s+1)))
    (h79 : members (deadTree 79)=[]) :
    (rows.getD (b+65) []).take 4∈live65 := by
  have hu := caps_phase65_universe_mem width rows hc b hb hw4
  rcases hcover _ hu with hd | hl
  · exact False.elim ((caps_negative_tree_excluded width rows hc b hb hw4 deadTree hstep h79) hd)
  · exact hl

#print axioms caps_negative_tree_excluded
#print axioms caps_phase65_four_prefix_survives
end W20ScalarT240.Terminal65FourPrefixThrough79
'''
def pin(data):return {'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()}
out=[]
for name,text in [('Terminal65FourPrefixThrough79Guards.lean.txt',guards),('Terminal65FourPrefixThrough79CertificateConsumer.lean.txt',consumer)]:
    p=DEST/name;p.write_text(text);out.append({'path':str(p.relative_to(ROOT)),**pin(p.read_bytes()),'status':'NOT_INVOKED'})
(ROOT/'LEAN_SOURCE_INDEX.json').write_text(json.dumps({'schema':'p196-terminal79-conditional-certificate-consumer-index-v1','files':out,'native_invocations':0,'finite_result':'PENDING_NO_QUERY'},indent=2)+'\n')
print(json.dumps(out,indent=2))
