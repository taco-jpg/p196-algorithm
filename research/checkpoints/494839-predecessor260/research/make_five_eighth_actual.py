from pathlib import Path
import hashlib, json, re

R=Path('/workspace/scratch/494839441414')
D=R/'root_pending/checkpoint260'
T=D/'source/P196/W20ScalarT240/Terminal0FiveEighthActual.lean'
parts=['''import P196.W20ScalarT240.Terminal0FiveEighthAlgebra
import P196.W20ScalarT240.Terminal0FiveSeventhActual

/-! Five actual suffix inlets are contracted by two reverse-normalization cells.
The same rows, caps proof, base, and scalar ports are retained throughout. -/
namespace W20ScalarT240.Terminal0FiveEighth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal0FiveTail Terminal0FiveSeventh Terminal5ThreeNineClosedProfile
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem prefix_getD (q p : List Nat) (n i : Nat)
    (hp : q.take n=p) (hi : i<n) : q.getD i 0=p.getD i 0 := by
  have h : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun xs : List Nat => xs.getD i 0) hp
  rw [take_getD q n i hi] at h
  exact h

private theorem prefix_highTwo (q p : List Nat) (scalar n i c : Nat)
    (hp : q.take n=p) (hi : i+1<n) (hn : n≤q.length)
    (hc : highCarryAt q scalar (i+2)=c) :
    highCarryAt q scalar i=Terminal9FourNineSmall.highTwo p i c := by
  have hi0 : i<n := by omega
  have h0 := highCarryAt_eq q scalar i (Nat.lt_of_lt_of_le hi0 hn)
  have h1 := highCarryAt_eq q scalar (i+1) (Nat.lt_of_lt_of_le hi hn)
  rw [h1,hc] at h0
  rw [prefix_getD q p n i hp hi0,prefix_getD q p n (i+1) hp hi] at h0
  exact h0

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤5) : base+t<240 := by omega

private theorem selected_y_lt (y : Nat) (hy : y=9 ∨ y=16 ∨ y=18) : y<19 := by omega

private theorem selected_y_four (y : Nat) (hy : y=9 ∨ y=16 ∨ y=18) :
    y=9 ∨ y=15 ∨ y=16 ∨ y=18 := by omega

''']

def extension(name,old_count,new_count):
    letters=list('abcdefg')[:old_count]
    prior=','.join(letters)
    tail=','.join('q.getD '+str(i)+' 0' for i in range(old_count,new_count))
    out=f'private theorem {name} (q : List Nat) ({" ".join(letters)} : Nat)\n'
    out+=f'    (hp : q.take {old_count}=[{prior}]) (hl : {new_count}≤q.length) :\n'
    out+=f'    q.take {new_count}=[{prior},{tail}] := by\n'
    for i in range(new_count):
        out+=f'  rcases q with _ | ⟨x{i},q⟩\n  · simp at hl\n'
    return out+'  simp_all\n\n'

parts.append(extension('extend_four_two',4,6))
parts.append(extension('extend_seven',7,8))
parts.append('''private theorem refined_seventh (z : Nat)
    (h : z=0 ∨ z=1 ∨ z=2 ∨ z=9 ∨ z=10 ∨ z=11)
    (ne2 : z≠2) (ne11 : z≠11) : z=0 ∨ z=1 ∨ z=9 ∨ z=10 := by omega

theorem caps_base_1736105_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (y z w : Nat) (hy : y=9 ∨ y=16 ∨ y=18)
    (hentry : (rows.getD base []).take 8=[17,3,6,10,5,y,z,w]) :
    w ∈ eighthChoices y z := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw
  have entry6 : (rows.getD base []).take 6=[17,3,6,10,5,y] := by
    have h := congrArg (fun q : List Nat => q.take 6) hentry
    simpa only [List.take_take] using h
  have entry7 : (rows.getD base []).take 7=[17,3,6,10,5,y,z] := by
    have h := congrArg (fun q : List Nat => q.take 7) hentry
    simpa only [List.take_take] using h
  have seventh := Terminal0FiveSeventh.caps_base_1736105_seventh_profile
    width rows hc base hb hw7 y z hy entry7
  obtain ⟨_selected,pref5,_cut5,cuts⟩ :=
    caps_base_1736105_selected_tail width rows hc base hb hw6 y
      (selected_y_four y hy) entry6
  have ports := edge_ports width base _ _
    (actual_edge width rows hc base (by simpa only [Nat.add_zero] using phase_lt base 0 hb (by decide)))
  have zb : z≤18 := ports.2.2.1 z (List.mem_of_mem_take (by rw [hentry]; simp))
  have wb : w≤18 := ports.2.2.1 w (List.mem_of_mem_take (by rw [hentry]; simp))
  let Y : Fin 19 := ⟨y,selected_y_lt y hy⟩
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  let W : Fin 19 := ⟨w,Nat.lt_succ_of_le wb⟩
  have q0 : (rows.getD base []).take 8=row0 Y Z W := hentry
''')

bits=list('abcde')
for phase,bit in enumerate(bits):
    n,out=(8,7) if phase==0 else (7,6) if phase==4 else (7,7)
    bound='hw' if phase==0 else 'hw7'
    rowarg='base' if phase==0 else f'(base+{phase})'
    srcarg=f'(base+{phase})'
    dst=f'row{phase+1} Y Z W '+ ' '.join(bits[:phase+1])
    parts.append(f'''  obtain ⟨{bit},{bit}a,e{phase}⟩ := caps_forward_prefix width rows hc base hb
    {phase} (by decide) {n} (by decide) {bound} {out} (by decide)
  change {bit}.val=highCarryAt (rows.getD {rowarg} []) (scalarCarry {rowarg}) {n} at {bit}a
  have q{phase+1} : (rows.getD (base+{phase+1}) []).take {out}={dst} := by
    change (rows.getD (base+{phase+1}) []).take {out}=
      (step {phase} ((rows.getD {srcarg} []).take {n}) {bit}.val).take {out} at e{phase}
    simpa only [Nat.add_zero,q{phase},row{phase+1}] using e{phase}
''')
for phase,bit in enumerate(bits):
    n,i,bound=(8,6,'hw') if phase==0 else (7,5,'hw7')
    rowarg='base' if phase==0 else f'(base+{phase})'
    pure='row0 Y Z W' if phase==0 else f'row{phase} Y Z W '+' '.join(bits[:phase])
    lt='(by simpa only [Nat.add_zero] using phase_lt base 0 hb (by decide))' if phase==0 else f'(phase_lt base {phase} hb (by decide))'
    parts.append(f'''  have len{phase} := (caps_head_data width rows hc {rowarg} {lt}).source_length
  have rec{phase} := prefix_highTwo (rows.getD {rowarg} []) ({pure})
    (scalarCarry {rowarg}) {n} {i} {bit}.val q{phase} (by decide)
    (by rw [len{phase}]; exact {bound}) {bit}a.symm
''')
parts.append('''  rw [rec0,rec1,rec2,rec3,rec4] at cuts
  have shape : (row5 Y Z W a b c d e).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) q5
    have h' : (rows.getD (base+5) []).take 4=(row5 Y Z W a b c d e).take 4 := by
      simpa only [List.take_take] using h
    exact h'.symm.trans pref5
  have len5 := (caps_head_data width rows hc (base+5) (phase_lt base 5 hb (by decide))).source_length
  have entry5six := extend_four_two (rows.getD (base+5) []) 7 10 3 9 pref5
    (by rw [len5]; exact hw6)
  have closed := caps_phase5_71039_closed_sixth_profile width rows hc base hb hw6
    ((rows.getD (base+5) []).getD 4 0) ((rows.getD (base+5) []).getD 5 0) entry5six
  have value4 := prefix_getD (rows.getD (base+5) []) (row5 Y Z W a b c d e)
    6 4 q5 (by decide)
  have value5 := prefix_getD (rows.getD (base+5) []) (row5 Y Z W a b c d e)
    6 5 q5 (by decide)
  rw [value4,value5] at closed
  exact eighth_certificate Y Z W a b c d e hy seventh cuts shape closed

#print axioms caps_base_1736105_eighth_profile

theorem caps_base_173610516_seventh_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (z : Nat) (hentry : (rows.getD base []).take 7=[17,3,6,10,5,16,z]) :
    z=0 ∨ z=1 ∨ z=9 ∨ z=10 := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw
  have len := (caps_head_data width rows hc base
    (by simpa only [Nat.add_zero] using phase_lt base 0 hb (by decide))).source_length
  have entry8 := extend_seven (rows.getD base []) 17 3 6 10 5 16 z hentry
    (by rw [len]; exact hw)
  have profile := caps_base_1736105_eighth_profile width rows hc base hb hw
    16 z ((rows.getD base []).getD 7 0) (Or.inr (Or.inl rfl)) entry8
  have old := Terminal0FiveSeventh.caps_base_1736105_seventh_profile
    width rows hc base hb hw7 16 z (Or.inr (Or.inl rfl)) hentry
  have ne2 : z≠2 := by
    intro h
    simp only [h,eighthChoices,List.not_mem_nil] at profile
  have ne11 : z≠11 := by
    intro h
    simp only [h,eighthChoices,List.not_mem_nil] at profile
  exact refined_seventh z (old.2.1 rfl) ne2 ne11

#print axioms caps_base_173610516_seventh_refined
end W20ScalarT240.Terminal0FiveEighth
''')

text=''.join(parts)
T.parent.mkdir(parents=True,exist_ok=True)
T.write_text(text)

def pin(value):
    b=value if isinstance(value,bytes) else value.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),
            'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}

starts=list(re.finditer(r'^(private )?theorem (\w+)',text,re.M));public=[]
for i,m in enumerate(starts):
    if m.group(1):continue
    end=starts[i+1].start() if i+1<len(starts) else len(text)
    block=text[m.start():end].split('\n#print axioms')[0].rstrip()
    sep=block.index(' := by')
    public.append({'name':m.group(2),'type':block[:sep],'full':block,
                   'span':[m.start(),m.start()+len(block)]})
checks=[
 ('two public contracts',len(public)==2),
 ('two audits',len(re.findall(r'^#print axioms ',text,re.M))==2),
 ('no proof holes',re.search(r'\b(sorry|admit)\b|^axiom ',text,re.M) is None),
 ('no evaluator directive',re.search(r'\bnative_decide\b|^#(?:eval|reduce)',text,re.M) is None),
 ('base+0 normalized before prefix rewrite','simpa only [Nat.add_zero,q0,row1] using e0' in text),
 ('five exact actual suffix witnesses',all(f'change {b}.val=highCarryAt' in text for b in bits)),
 ('two-cell carry contraction at6 then5','8 6 a.val q0' in text and all(f'7 5 {b}.val q{i}' in text for i,b in enumerate(bits[1:],1))),
 ('same caps closed sixth consumer','caps_phase5_71039_closed_sixth_profile width rows hc base hb hw6' in text),
 ('same caps seventh consumer','caps_base_1736105_seventh_profile\n    width rows hc base hb hw7' in text),
 ('no additional Selection premise','(h17 :' not in text and '(selection :' not in text),
 ('width8 in both public contracts',all('(hw : 8≤width)' in x['type'] for x in public)),
]
for phase in range(5):
    n,out=(8,7) if phase==0 else (7,6) if phase==4 else (7,7)
    checks.append((f'exact edge{phase} crop{n}to{out}',re.search(r'\b'+str(phase)+r' \(by decide\) '+str(n)+r' \(by decide\) \w+ '+str(out)+r' \(by decide\)',text) is not None))
assert all(c for _,c in checks),[n for n,c in checks if not c]
suppliers=[D/'source/P196/W20ScalarT240'/n for n in ['Terminal0FiveEighthAlgebra.lean','Terminal0FiveSeventhActual.lean','Terminal5ThreeNineClosedProfile.lean']]
suppliers.append(R/'semantic_pending/return_five_six_trap/five_tail_actual_next_base_repair/source/P196/W20ScalarT240/Terminal0FiveTailActual.lean')
record={'schema':'p196-five-eighth-actual-author-contract-v1','status':'SOURCE_CONTRACT_CHECKED_NATIVE_PENDING',
 'source':pin(text),'local_source':str(T),'generator':pin(Path(__file__).read_bytes()),'public':public,
 'suppliers':[{'path':str(p),'pin':pin(p.read_bytes())} for p in suppliers],
 'checks':[{'name':n,'pass':c} for n,c in checks],'passed':sum(c for _,c in checks),'failed':0,
 'native_owner':'root','author_native_invocations':0,'finite_predicate_evaluations':0,
 'scope':'Actual same-row attachment only; Root owns finite certificate, Return wrapper, first native, and publication.'}
contract=D/'FIVE_EIGHTH_ACTUAL_CONTRACT.json'
contract.write_text(json.dumps(record,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'source':record['source'],'generator':record['generator'],'checks':record['passed'],'contract':pin(contract.read_bytes())},indent=2))
