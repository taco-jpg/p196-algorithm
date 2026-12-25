from pathlib import Path
import hashlib,json,re
p=Path(__file__).parent
cap=(p/'RootEightOpeningThirteenTwelveFront.lean').read_text()
old=(p/'RootEightPhaseTenTwelveOneThirteenTwelveHeads.lean').read_text()
assert hashlib.sha256(cap.encode()).hexdigest()=='85f368314d184644f4fc01c584b32242c99a3ec375cf1e43eead4258191c29a0'
assert hashlib.sha256(old.encode()).hexdigest()=='730da616b4d95f1f0c94a7c2d557d9036407cc277bff2e9c0b01c8e2ea4cf8c3'
name='returning_phase10_twelve_one_thirteen_twelve_phase9_heads'
i=old.index('theorem '+name)
j=old.index(' := by',i)
header=old[i:j]
new_name='returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads'
new_header=header.replace(name,new_name,1)
suffix='PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet (D.headD 0)'
assert new_header.endswith(suffix)
new_suffix = ' ∧\n          ThirteenTwelveFourthHeads.SevenFourthSet (F.headD 0) ∧\n          ThirteenTwelveFourthHeads.SevenLinkedFronts (F.headD 0)\n            (exitCarry F.tail.reverse 0) (E.headD 0)\n            (exitCarry E.tail.reverse 0) (D.headD 0)'
new_header += new_suffix
k=old.index('  obtain ⟨hold,',j)
l=old.index('  have hu13',k)
obtain=old[k:l]
assert obtain.count('hfour⟩')==1
obtain=obtain.replace('hfour⟩','hfour,hset⟩').replace('returning_phase10_twelve_one_phase7_four_fronts',name)
assert obtain.count('Q h R z hz hrow10 V B htrace')==1
obtain=obtain.replace('Q h R z hz hrow10 V B htrace','Q h R z hz hrow10 V B htrace hs hv')
t=cap[cap.rindex('  exact ⟨U,a,A,b,B,'):]
t=t[len('  exact ⟨'):t.index('⟩')]
fields=[s.strip() for s in t.replace('\n','').split(',')]
assert fields[-2:] == ['hFbound','hFbound15']
pattern=', '.join('hbound' if s=='hFbound' else '_' for s in fields)
ret=old[old.rindex('  exact ⟨hold,'):]
ret=ret[:ret.index('⟩')+1]
assert ret.endswith('hfour,hset⟩')
ret=ret[:-1]+',hFourth.1,hFourth.2⟩'
pre='''import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneThirteenTwelveHeads
import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFront

/-! A same-word join of the opening phase6 residual with the later
phase8--13 filter in the thirteen/twelve arm. The previous full B12
producer remains a literal conclusion prefix before the added bound. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveFourthHeads

abbrev SevenFourthSet (f : Nat) : Prop :=
  f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=16

abbrev SevenLinkedFronts (f c e k d : Nat) : Prop :=
  (f=11 ∧ c=1 ∧ e=4 ∧ d=10) ∨
  (f=12 ∧ c=0 ∧ e=5 ∧ d=11) ∨
  (f=12 ∧ c=1 ∧ e=6 ∧ d=12) ∨
  (f=13 ∧ c=0 ∧ e=7 ∧ d=13) ∨
  (f=14 ∧ c=0 ∧ e=9 ∧ k=0 ∧ d=15) ∨
  (f=16 ∧ c=0 ∧ e=13 ∧ d=10) ∨
  (f=16 ∧ c=1 ∧ e=14 ∧ d=11)

private theorem scalar_fourth_filter
    (f c e k d : Nat) (hf : f≤16) (hc : c≤1) (hk : k≤1)
    (hFr : (f+c)/10=1)
    (he : e=(f+1)%10+(f+c)%10)
    (hd : d=e%10+(6+(e+k)/10)%10)
    (hset : PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet d) :
    SevenFourthSet f ∧ SevenLinkedFronts f c e k d := by
  have hHead : SevenFourthSet f := by
    by_cases hgood : SevenFourthSet f
    · exact hgood
    · have hlo : 9≤f := by omega
      have hbad : f=9 ∨ f=10 ∨ f=15 := by
        simp only [SevenFourthSet] at hgood
        omega
      simp only [PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet] at hset
      rcases hbad with rfl|rfl|rfl <;> omega
  have hlinked : SevenLinkedFronts f c e k d := by
    have hheads := hHead
    simp only [SevenFourthSet] at hheads
    simp only [PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet] at hset
    rcases hheads with rfl|rfl|rfl|rfl|rfl <;>
      simp only [SevenLinkedFronts] <;> omega
  exact ⟨hHead,hlinked⟩

/-- The carries are the reverse exits of the actual F and E tails.
The complete aligned E word and phase8 terminal16 equation are inputs. -/
theorem aligned_one_zero_phase8_head_filter
    (F E D : List Nat) (hF : bounded F) (hFne : F≠[])
    (hupper : F.headD 0≤16) (hE : bounded E) (hDne : D≠[])
    (hFr : exitCarry F.reverse 0=1)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hfull : phase8Residual E 0 6=D++[16])
    (hset : PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet (D.headD 0)) :
    SevenFourthSet (F.headD 0) ∧
      SevenLinkedFronts (F.headD 0) (exitCarry F.tail.reverse 0)
        (E.headD 0) (exitCarry E.tail.reverse 0) (D.headD 0) := by
  cases F with
  | nil => exact False.elim (hFne rfl)
  | cons f J =>
    have hJ : bounded J := by
      intro x hx
      exact hF x (List.mem_cons_of_mem f hx)
    let c := exitCarry J.reverse 0
    have hc : c≤1 := exit_bound J.reverse 0 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hFr' : (f+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hFr
    let e := (f+1)%10+(f+c)%10
    let K := N152CarrySeparation.NeutralRunInverse.aligned J ((f+1)/10) 0++[8]
    have hEword : E=e::K := by
      simpa only [aligned_cons,List.cons_append,c,e,K] using hEfull
    have hK : bounded K := by
      intro x hx
      apply hE x
      rw [hEword]
      exact List.mem_cons_of_mem e hx
    let k := exitCarry K.reverse 0
    have hk : k≤1 := exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hEr : exitCarry (e::K).reverse 0=(e+k)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,k]
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons d L =>
      have hd : d=e%10+(6+(e+k)/10)%10 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hfull
        rw [hEword] at hh
        change e%10+(6+exitCarry (e::K).reverse 0)%10=d at hh
        simpa only [hEr] using hh.symm
      have hresult := scalar_fourth_filter f c e k d
        hupper hc hk hFr' rfl hd hset
      simpa only [List.headD_cons,List.tail_cons,hEword,c,k] using hresult

end ThirteenTwelveFourthHeads

/-- The F here is identified through the entire same Q7 word before
the opening upper bound and later phase9 restriction are combined. -/
'''
body=''' := by
'''+obtain+'''  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hports : x=6 ∧ k=0 ∧ l=1 ∧ exitCarry F.reverse 0=1 := by
    have hrows := hfour
    simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
    omega
  obtain ⟨hx6,hk0,hlone,hFr0⟩ := hports
  have hrow7' : Q 7=8::13::12::F := by
    simpa only [hUword,hu13,hv12] using h7word
  have hupper : F.headD 0≤16 := by
    obtain ⟨'''+pattern+'''⟩ :=
      returning_phase0_seven_thirteen_twelve_complete_front Q h F hrow7'
    exact hbound
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hlone] using hEfull
  have hfull6 : phase8Residual E 0 6=D++[16] := by
    simpa only [hx6,hk0] using hfull
  have hFourth := ThirteenTwelveFourthHeads.aligned_one_zero_phase8_head_filter
    F E D hF hFne hupper hE hDne hFr0 hEfull1 hfull6 hset
'''+ret+'\n\n'
tail='''#print axioms ThirteenTwelveFourthHeads.aligned_one_zero_phase8_head_filter
#print axioms returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads
end UniformCapLeftTailDynamics
'''
src=pre+new_header+body+tail
target=p/'RootEightThirteenTwelveFourthHeads.lean'
target.write_text(src)
report={'status':'SOURCE_ONLY_NATIVE_PENDING','module':'P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourthHeads','source_sha256':hashlib.sha256(src.encode()).hexdigest(),'bytes':len(src.encode()),'old_b12_source_sha256':'730da616b4d95f1f0c94a7c2d557d9036407cc277bff2e9c0b01c8e2ea4cf8c3','opening_source_sha256':'85f368314d184644f4fc01c584b32242c99a3ec375cf1e43eead4258191c29a0','opening_constructor_fields':len(fields),'bound_field_index':fields.index('hFbound'),'literal_prior_header_retained':new_header.replace(new_name,name,1).removesuffix(new_suffix)==header,'endpoints':['UniformCapLeftTailDynamics.ThirteenTwelveFourthHeads.aligned_one_zero_phase8_head_filter','UniformCapLeftTailDynamics.'+new_name]}
assert report['literal_prior_header_retained']
(p/'late_join_source_report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
