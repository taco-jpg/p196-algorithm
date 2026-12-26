"""Text-only construction of physical adapters; no execution of Lean."""
from pathlib import Path
import json
ROOT=Path(__file__).resolve().parent
old=json.loads((ROOT.parent/'after_first_four/final/HELPER_INPUTS.json').read_text())
common=''.join(old['helpers'][k]+'\n' for k in ['back','growth','nongrowth'])
common+='''private structure GrowthFacts (a e : Nat → Nat) (A z : Nat) : Prop where
  value_bound : a (z+1)≤18
  low_bound : carry a ((z+1)+1)≤1
  back_bound : carry a (A-(z+1))≤1
  next_back_bound : carry a (A-((z+1)+1))≤1
  previous_back : carry a (A-z)=(a z+carry a (A-(z+1)))/10
  current_back : carry a (A-(z+1))=(a (z+1)+carry a (A-((z+1)+1)))/10
  low_equation : carry a ((z+1)+1)=(a (z+1)+carry a (z+1))/10
  growth : e (z+1)+10*carry a (A-z)=output a (z+1)+a z+carry a (A-(z+1))
  balance : e (z+1)+10*carry a (A-z)+10*carry a ((z+1)+1)=
    a (z+1)+carry a (z+1)+a z+carry a (A-(z+1))
  output_bound : output a (z+1)≤9

private theorem growth_facts
    (a e : Nat → Nat) (A E z : Nat)
    (ha : Admissible A a) (hAE : E=A+1) (hag : carry a A=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p) (hroom : z+1<A) :
    GrowthFacts a e A z := by
  have hz : z<A := by omega
  have hwE : z+1<E := by omega
  have hprev : (z+1)-1=z := by omega
  have hg := growth_identity a A (z+1) ha hag (by omega) hroom
  rw [hprev,hae (z+1) hwE] at hg
  have hc := column_equation a (z+1)
  refine ⟨ha.2.2.1 (z+1) hroom,
    carry_bounded a A ha.2.2.1 ((z+1)+1) (by omega),
    carry_bounded a A ha.2.2.1 (A-(z+1)) (Nat.sub_le A (z+1)),
    carry_bounded a A ha.2.2.1 (A-((z+1)+1)) (Nat.sub_le A ((z+1)+1)),
    back_equation a A z ha hz,back_equation a A (z+1) ha hroom,rfl,hg,?_,
    output_bounded a (z+1)⟩
  omega

private theorem selected_next_room
    (x A E L : Nat) (_hL30 : 30≤L) (_hEA : E=A+1) (_hLE : L=E+1)
    (_hcenter : x<(E-1)/2) : x+2<A ∧ x+2<E ∧ x+2<L := by
  omega

private theorem selected_original_index (x r : Nat) (_hxr : x=13+r) :
    (12+r)+1=x := by omega

private theorem singleton_nine_interval
    (q : Nat → Nat) (z : Nat) (hz9 : q z=9) :
    ∀ j, z≤j → j<z+1 → q j=9 := by
  intro j hj hj'
  have he : j=z := by omega
  simpa only [he] using hz9
'''
(ROOT/'COMMON_HELPERS.lean.txt').write_text(common)
outs=[]
for kind,lo,back in [('Four',(0,0,0),(1,1,1)),('Seven',(0,1,0),(0,1,1)),('Eight',(0,1,1),(1,0,1))]:
    name=kind.lower()
    s=f'''private theorem outgoing_next_{name}
    (u : Nat → Nat) (L w : Nat) (hu : Admissible L u) (hw : w<L)
    (hU0 : carry u L=0) (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u w={lo[0]}) (hUB : carry u (L-w)={back[0]})
    (hTL : carry (nextColumns u L) w={lo[1]})
    (hTB : carry (nextColumns u L) (L-w)={back[1]})
    (hRL : carry (nextColumns (nextColumns u L) L) w={lo[2]})
    (hRB : carry (nextColumns (nextColumns u L) L) (L-w)={back[2]})
'''
    if kind=='Eight':s+='    (hv13 : u w≤13)\n'
    s+=f'''    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9) :
    AfterFourNine{kind}Outgoing u L w := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T w={lo[1]} at hTL
  change carry T (L-w)={back[1]} at hTB
  change carry R w={lo[2]} at hRL
  change carry R (L-w)={back[2]} at hRB
  change Q w=0 ∨ Q w=1 ∨ Q w=2 ∨ Q w=4 ∨ Q w=9 at hCover
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hEta := carry_bounded u L hu.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have hTheta := carry_bounded T L hT.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have hPhi := carry_bounded R L hR.2.2.1 (L-(w+1)) (Nat.sub_le L (w+1))
  have ub := back_equation u L w hu hw
  have tb := back_equation T L w hT hw
  have rb := back_equation R L w hR hw
  rw [hUB] at ub
  rw [hTB] at tb
  rw [hRB] at rb
  have ul : carry u (w+1)=(u w+{lo[0]})/10 := by
    change (u w+carry u w)/10=(u w+{lo[0]})/10
    rw [hUL]
  have tl : carry T (w+1)=(T w+{lo[1]})/10 := by
    change (T w+carry T w)/10=(T w+{lo[1]})/10
    rw [hTL]
  have rl : carry R (w+1)=(R w+{lo[2]})/10 := by
    change (R w+carry R w)/10=(R w+{lo[2]})/10
    rw [hRL]
  have ut := nongrowth_equation u L w hu hw hU0
  have tr := nongrowth_equation T L w hT hw hT0
  have rq := nongrowth_equation R L w hR hw hR0
  change T w+10*(carry u (w+1)+carry u (L-w))=
    2*u w+carry u w+carry u (L-(w+1)) at ut
  change R w+10*(carry T (w+1)+carry T (L-w))=
    2*T w+carry T w+carry T (L-(w+1)) at tr
  change Q w+10*(carry R (w+1)+carry R (L-w))=
    2*R w+carry R w+carry R (L-(w+1)) at rq
  rw [hUL,hUB] at ut
  rw [hTL,hTB] at tr
  rw [hRL,hRB] at rq
  exact next_{name}_scalar (u w) (T w) (R w) (Q w)
    (carry u (L-(w+1))) (carry T (L-(w+1))) (carry R (L-(w+1)))
    (carry u (w+1)) (carry T (w+1)) (carry R (w+1))
    hEta hTheta hPhi (hu.2.2.1 w hw) (hT.2.2.1 w hw) (hR.2.2.1 w hw)
'''
    if kind=='Eight':s+='    hv13\n'
    s+='    ub tb rb (by simpa only [Nat.add_zero] using ul)\n'
    s+='    (by simpa only [Nat.add_zero] using tl) (by simpa only [Nat.add_zero] using rl)\n'
    s+='    (by simpa only [Nat.add_zero] using ut)\n'
    s+='    (by simpa only [Nat.add_zero] using tr) (by simpa only [Nat.add_zero] using rq) hCover\n'
    outs.append(s)
(ROOT/'OUTGOING_HELPERS.lean.txt').write_text('\n'.join(outs))
seed_defs='''private def FourASeed (a e : Nat → Nat) (A z k : Nat) : Prop :=
  (k=4 ∧ e z=9 ∧ a z=9 ∧ carry a (z+1)=0 ∧ carry a (A-(z+1))=1) ∨
  (k=5 ∧ e z=9 ∧ ((a z=0 ∧ carry a (z+1)=0) ∨
    (a z=9 ∧ carry a (z+1)=1 ∧ carry a (A-(z+1))=1)))

private def SevenASeed (a e : Nat → Nat) (_A z k : Nat) : Prop :=
  (k=4 ∧ e z=2 ∧ a z=12 ∧ carry a (z+1)=1) ∨
  (k=5 ∧ e z=11 ∧ ((a z=2 ∧ carry a (z+1)=0) ∨
    (a z=11 ∧ carry a (z+1)=1)))

private def EightASeed (a e : Nat → Nat) (_A z k : Nat) : Prop :=
  (k=4 ∧ e z=3 ∧ a z=13 ∧ carry a (z+1)=1) ∨
  (k=5 ∧ e z=12 ∧ ((a z=3 ∧ carry a (z+1)=0) ∨
    (a z=12 ∧ carry a (z+1)=1)))
'''
seed_lemmas=[]
for index,(kind,n) in enumerate([('Four',4),('Seven',7),('Eight',8)]):
    s=f'''private theorem select_{kind.lower()}_a_seed
    (a e u : Nat → Nat) (A E i k : Nat)
    (hFirst : FirstFourPhaseProfile a e A E i k)
    (hAP : AfterFourAProfile a e u A i k)
    (hU : u ((i+1)+1)={n}) : {kind}ASeed a e A ((i+1)+1) k := by
  let j := i+1
  let z := j+1
  change u z={n} at hU
  unfold FirstFourPhaseProfile at hFirst
  obtain ⟨_hE14,_hEL,_hEB,_hEBNext,_hALBound,_hABBound,
    _hALNextBound,_hABNextBound,hCases⟩ := hFirst
  rcases hCases with hFour | hFiveNine | hFiveEighteen
  · obtain ⟨hk4,_hPrevious,_haNine,_hLowJ,_hBackPrevious,
      _hBackJ,_hLowZ,_hBackZ,_hNextRoom⟩ := hFour
    rcases hAP.1 hk4 with h4 | h7 | h8
'''
    for j,hn in enumerate(['h4','h7','h8']):
        if j!=index:
            s+=f'    · have hOther := {hn}.1\n      change u z={ [4,7,8][j] } at hOther\n      omega\n'
        else:
            pats=['_hu,he,ha,hl,hb','_hu,he,ha,hl','_hu,he,ha,hl'][j]
            tup=['hk4,he,ha,hl,hb','hk4,he,ha,hl','hk4,he,ha,hl'][j]
            s+=f'    · obtain ⟨{pats}⟩ := {hn}\n      exact Or.inl ⟨{tup}⟩\n'
    s+='''  · obtain ⟨hk5,_hPrevious,haNine,_hLowJ,_hBackPrevious,
      _hBackJ,_hLowZ,_hBackZ,_hNextRoom⟩ := hFiveNine
    rcases hAP.2.1 hk5 haNine with h4 | h7 | h8
'''
    for j,hn in enumerate(['h4','h7','h8']):
        if j!=index:s+=f'    · have hOther := {hn}.1\n      change u z={ [4,7,8][j] } at hOther\n      omega\n'
        else:s+=f'    · obtain ⟨_hu,he,ha,hl⟩ := {hn}\n      exact Or.inr ⟨hk5,he,Or.inl ⟨ha,hl⟩⟩\n'
    s+='''  · obtain ⟨hk5,haEighteen,_hBackJ,_hLowZ,_hPrevious⟩ := hFiveEighteen
    rcases hAP.2.2 hk5 haEighteen with ⟨_hb0,hLow⟩ | ⟨_hb1,hHigh⟩
    · rcases hLow with h4 | h7 | h8
'''
    for j,hn in enumerate(['h4','h7','h8']):
        if j!=index:s+=f'      · have hOther := {hn}.1\n        change u z={ [4,7,8][j] } at hOther\n        omega\n'
        else:s+=f'      · obtain ⟨_hu,he,ha,hl⟩ := {hn}\n        exact Or.inr ⟨hk5,he,Or.inl ⟨ha,hl⟩⟩\n'
    s+='    · rcases hHigh with h4 | h7 | h8\n'
    for j,hn in enumerate(['h4','h7','h8']):
        if j!=index:s+=f'      · have hOther := {hn}.1\n        change u z={ [4,7,8][j] } at hOther\n        omega\n'
        else:
            pats='_hu,he,ha,hl,hb' if j==0 else '_hu,he,ha,hl'
            tup='ha,hl,hb' if j==0 else 'ha,hl'
            s+=f'      · obtain ⟨{pats}⟩ := {hn}\n        exact Or.inr ⟨hk5,he,Or.inr ⟨{tup}⟩⟩\n'
    seed_lemmas.append(s)
(ROOT/'SEED_HELPERS.lean.txt').write_text(seed_defs+'\n'+'\n'.join(seed_lemmas))
print(json.dumps({'copied_helpers':3,'outgoing_adapters':3,'seed_projections':3}))
