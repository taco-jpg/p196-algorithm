"""Materialize Lean certificates from the completed journal; no transitions run."""
from pathlib import Path
import hashlib
import json

HERE = Path(__file__).resolve().parent
OUT = HERE / 'source/P196/N228RootPrefix1741314'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(HERE/'result.json') == '5810941da233030932aa97bc570e98cfeb3d9228b17641c076d4459d8fb1c18a'
assert sha(HERE/'transition_journal.jsonl') == '80c0aece42eaff59e01145ca92216b933f1c398be98ce9350a4f6c3a92dcf102'
assert sha(HERE/'known_families.json') == '97d15fa9f7d12da72b7d27fdac48b094adf6a7872b856fcb310719257dc68c44'
assert not OUT.exists()
OUT.mkdir(parents=True)
result = json.loads((HERE/'result.json').read_text())
known = json.loads((HERE/'known_families.json').read_text())['families']
events = [json.loads(line) for line in (HERE/'transition_journal.jsonl').read_text().splitlines()]
assert len(events) == 1828
journal = {}
for offset in range(0,len(events),2):
    intent,done = events[offset:offset+2]
    assert intent['status']=='INTENT' and done['status']=='COMPLETED'
    assert intent['sequence']==done['sequence']==offset//2+1
    assert intent['key']==done['key'] and intent['origins']==done['origins']
    t,p,b = done['key']; key=(t,tuple(p),b)
    assert key not in journal
    journal[key] = done['result']
groups = [('Low',3,5,'174133'),('Middle',4,12,'1741359'),('High',120,13,'1741359')]
lit = lambda x: json.dumps(x,separators=(',',':'))
pairs = lambda x:'['+','.join('(%d,%d)'%tuple(p) for p in x)+']'
header = '''namespace N228RootPrefix1741314
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge MovingWall N76CycleLift
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

'''
data = ['import P196.N228RootPrefix174133.Basic\nimport P196.N228RootPrefix1741359.Basic\n\n',header]
data.append('''/-- Combine disjoint source blocks without repeating their finite checks. -/
theorem check_append (f : Frame) (D S T : List (List Nat)) (I J : List (Nat × Nat))
    (hI : N228IndexedPrefixCertificate.check f D S I = true)
    (hJ : N228IndexedPrefixCertificate.check f D T J = true) :
    N228IndexedPrefixCertificate.check f D (S++T) (I++J) = true := by
  induction S generalizing I with
  | nil =>
    cases I with
    | nil => exact hJ
    | cons ij I => simp [N228IndexedPrefixCertificate.check] at hI
  | cons P S ih =>
    cases I with
    | nil => simp [N228IndexedPrefixCertificate.check] at hI
    | cons ij I =>
      rcases ij with ⟨i,j⟩
      have hs : (N228IndexedPrefixCertificate.choiceCheck f D P 0 i = true ∧
          N228IndexedPrefixCertificate.choiceCheck f D P 1 j = true) ∧
          N228IndexedPrefixCertificate.check f D S I = true := by
        simpa only [N228IndexedPrefixCertificate.check,Bool.and_eq_true] using hI
      have ht := ih I hs.2
      simpa only [List.cons_append,N228IndexedPrefixCertificate.check,Bool.and_eq_true]
        using And.intro hs.1 ht

''')
layers={}; targets={}; indices={}; binding=[]
for label,mask,stop,old in groups:
    layers[label]=[[row['prefix'] for row in layer if row['origins']&mask]
                   for layer in result['states'][:stop+1]]
    for t in range(stop):
        data.append(f'def {label.lower()}{t} : List (List Nat) := {lit(layers[label][t])}\n\n')
        dst=known[old][str(stop)] if t+1==stop else layers[label][t+1]
        target=f'N228RootPrefix{old}.prefixes{stop}' if t+1==stop else f'{label.lower()}{t+1}'
        targets[label,t]=target
        rows=[]
        for p in layers[label][t]:
            pair=[]
            for b in (0,1):
                value=journal[t,tuple(p),b]
                assert value['kind']!='TOO_SHORT'
                if value['kind']=='REJECTED':pair.append(0)
                else:
                    z=value['prefix']
                    j=next((j for j,q in enumerate(dst) if z[:len(q)]==q),None)
                    assert j is not None
                    pair.append(j)
            rows.append(pair)
        indices[label,t]=rows
        binding.append({'group':label,'phase':t,'source_rows':layers[label][t],
                        'target':target,'target_rows':dst,'indices':rows,
                        'source_of_transitions':'completed once-only journal; no evaluation in generator'})
data.append('#print axioms check_append\nend N228RootPrefix1741314\n')
(OUT/'Data.lean').write_text(''.join(data))
previous='Data'
for start in (0,4,8,12):
    name=f'Phase{start:02d}'
    text=[f'import P196.N228RootPrefix1741314.{previous}\n\n',header]
    printed=[]
    for label,mask,stop,old in groups:
        for t in range(start,min(start+4,stop)):
            src=layers[label][t]; ids=indices[label,t]; dst=targets[label,t]
            stem=f'{label.lower()}{t}'
            text.append(f'def {stem}Indices : List (Nat × Nat) := {pairs(ids)}\n\n')
            text.append(f'theorem {stem}_checked : N228IndexedPrefixCertificate.check\n    (tableFrame {t}) {dst} {stem} {stem}Indices = true := by\n')
            blocks=[(src[i:i+24],ids[i:i+24]) for i in range(0,len(src),24)]
            for i,(ps,js) in enumerate(blocks):
                text.append(f'  have h{i} : N228IndexedPrefixCertificate.check (tableFrame {t}) {dst}\n      {lit(ps)} {pairs(js)} = true := by\n    decide +kernel\n')
            proof=f'h{len(blocks)-1}'
            for i in reversed(range(len(blocks)-1)):
                proof=f'(check_append _ _ _ _ _ _ h{i} {proof})'
            text.append(f'  exact {proof}\n\n')
            text.append(f'''theorem {stem}_transfer (Q Z : List Nat) (hE : Accept (tableFrame {t}) Q Z)
    (hp : HasPrefix {stem} Q) : HasPrefix {dst} Z :=
  N228IndexedPrefixCertificate.indexed_transfer (tableFrame {t})
    {stem} {dst} {stem}Indices Q Z
    (by decide) (by decide) (by decide) {stem}_checked hp hE

''')
            printed.append(stem+'_transfer')
    text.append(f'#print axioms {printed[-1]}\nend N228RootPrefix1741314\n')
    (OUT/(name+'.lean')).write_text(''.join(text));previous=name

text=['import P196.N228RootPrefix1741314.Phase12\n\n',header]
for label,mask,stop,old in groups:
    stem=label.lower()
    text.append(f'''theorem {stem}_impossible (Q : Nat → List Nat)
    (h0 : HasPrefix {stem}0 (Q 0))
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
''')
    for t in range(stop):
        text.append(f'  have h{t+1} := {stem}{t}_transfer (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n')
    if label=='Low':
        for t in range(5,12):text.append(f'  have h{t+1} := N228RootPrefix174133.step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n')
        text.append('  have h12old : HasPrefix N228RootPrefix174132.prefixes12 (Q 12) := by\n    simpa only [N228RootPrefix174133.prefixes12_eq_old] using h12\n')
        for t in range(12,23):
            inp='h12old' if t==12 else f'h{t}'
            text.append(f'  have h{t+1} := N228RootPrefix174132.step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) {inp}\n')
    else:
        for t in range(stop,23):
            ns='1741359' if t<20 else '174132'
            text.append(f'  have h{t+1} := N228RootPrefix{ns}.step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n')
    text.append('  obtain ⟨S,hS,_,_⟩ := h23\n  exact List.not_mem_nil hS\n\n')
text.append('''theorem no_literal_remaining (Q : Nat → List Nat) (w : Nat) (T : List Nat)
    (hw : 11≤w) (hw' : w≤17) (hroot : Q 0=[17,4,13,14,w]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have hc : w=11 ∨ w=12 ∨ w=13 ∨ w=14 ∨ w=15 ∨ w=16 ∨ w=17 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
''')
for w in range(11,18):
    group='low' if w<=12 else 'middle' if w==13 else 'high'
    text.append(f'  · exact {group}_impossible Q ⟨[17,4,13,14,{w}],by decide,T,hroot⟩ hE\n')
text.append('''
/-- A short-word closing case gives fifth4. Its first edge is checked directly
against the same saved middle family; no additional reachability probe is used. -/
theorem four_initial_checked : N228IndexedPrefixCertificate.check
    (tableFrame 0) middle1 [[17,4,13,14,4]] [(0,0)] = true := by
  decide +kernel

theorem no_literal_fifth_four (Q : Nat → List Nat) (T : List Nat)
    (hroot : Q 0=[17,4,13,14,4]++T)
    (hE : ∀ t, t < 23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h0 : HasPrefix [[17,4,13,14,4]] (Q 0) :=
    ⟨[17,4,13,14,4],by decide,T,hroot⟩
  have h1 := N228IndexedPrefixCertificate.indexed_transfer (tableFrame 0)
    [[17,4,13,14,4]] middle1 [(0,0)] (Q 0) (Q 1)
    (by decide) (by decide) (by decide) four_initial_checked h0 (hE 0 (by decide))
''')
for t in range(1,12):text.append(f'  have h{t+1} := middle{t}_transfer (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n')
for t in range(12,23):
    ns='1741359' if t<20 else '174132'
    text.append(f'  have h{t+1} := N228RootPrefix{ns}.step{t} (Q {t}) (Q {t+1}) (hE {t} (by decide)) h{t}\n')
text.append('  obtain ⟨S,hS,_,_⟩ := h23\n  exact List.not_mem_nil hS\n\n')
for name,params,shape,apply in [
 ('remaining','(w : Nat) (T : List Nat) (hw : 11≤w) (hw\' : w≤17)','[17,4,13,14,w]++T','no_literal_remaining (fun i => Q (76*k.val+i)) w T hw hw\''),
 ('fifth_four','(T : List Nat)','[17,4,13,14,4]++T','no_literal_fifth_four (fun i => Q (76*k.val+i)) T')]:
    text.append(f'''theorem first228_no_{name} (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) {params} :
    Q (76*k.val) ≠ {shape} := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  apply {apply}
    (by simpa only [Nat.add_zero] using hroot)
  intro i hi
  have ht : 76*k.val+i < 228 := by omega
  have ht' : 76*k.val+i+1 < 228 := by omega
  have hm : (76*k.val+i)%76=i := by omega
  have hz : (76*k.val+i+1)%228 = 76*k.val+(i+1) := by omega
  have he := hl (76*k.val+i) ht
  simpa only [hm,Nat.mod_eq_of_lt ht,hz] using he

''')
for endpoint in ['no_literal_remaining','no_literal_fifth_four','first228_no_remaining','first228_no_fifth_four']:
    text.append('#print axioms '+endpoint+'\n')
text.append('end N228RootPrefix1741314\n');(OUT/'Opening.lean').write_text(''.join(text))
text=['''import P196.N228RootPrefix1741314.Opening
import P196.N228ClosingPrefix174.StrictEven
import P196.N228RootPrefix174131418.Basic

''',header,'''open N152CarrySeparation NeutralRunInverse N228ClosingPrefix N228ClosingPrefix174

/-- The four-cell word has no genuine closingOdd predecessor. -/
theorem no_exact_four (Z : List Nat)
    (h : Accept closingOdd Z [17,4,13,14]) : False := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z [14] h
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    rw [aligned_cons] at wD
    have hn := congrArg List.length wD
    simp only [List.cons_append,List.length_cons,List.length_append,List.length_nil] at hn
    omega

/-- At width five, the actual final border fixes the fifth coefficient4. -/
theorem exact_five_last_four (Z : List Nat) (w : Nat)
    (h : Accept closingOdd Z [17,4,13,14,w]) : w=4 := by
  obtain ⟨D,rfl,bD,gD,wD⟩ := phase75_prefix17413_cut Z [14,w] h
  cases D with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wD
  | cons e E =>
    cases E with
    | nil =>
      simp [exitCarry] at gD
      simp [NeutralRunInverse.aligned,digits,exitCarry,gD] at wD
      omega
    | cons f F =>
      rw [aligned_cons,aligned_cons] at wD
      have hn := congrArg List.length wD
      simp only [List.cons_append,List.length_cons,List.length_append,List.length_nil] at hn
      omega

/-- Whole fourth14 exclusion, with arbitrary suffix and no width premise.
The three original lap roots are indexed independently. -/
theorem first228_no_prefix1741314 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [17,4,13,14]++T := by
  intro hroot
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (Q (76*k.val)) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz] using he1
  have hr : 76*k.val<228 := by omega
  have hr1 : 76*k.val+1<228 := by omega
  have hm0 : (76*k.val)%76=0 := by omega
  have hOpen : Accept (tableFrame 0) (Q (76*k.val)) (Q (76*k.val+1)) := by
    simpa only [hm0,Nat.mod_eq_of_lt hr,Nat.mod_eq_of_lt hr1] using hl (76*k.val) hr
  rw [hroot] at h75
  cases T with
  | nil => exact no_exact_four (Q (s+1)) h75
  | cons w U =>
    cases U with
    | nil =>
      have hw := exact_five_last_four (Q (s+1)) w h75
      subst w
      exact first228_no_fifth_four Q h k [] (by simpa using hroot)
    | cons u U =>
      have hlow := first228_prefix17413_even_strict Q h k 7 w u U
        (by decide) (by decide) (by simpa using hroot)
      have hw : w≤18 := hOpen.1 w (by rw [hroot]; simp)
      by_cases he : w=18
      · subst w
        exact N228RootPrefix174131418.first228_no_prefix174131418 Q h k (u::U)
          (by simpa using hroot)
      · exact first228_no_remaining Q h k w (u::U) (by omega) (by omega)
          (by simpa using hroot)

#print axioms no_exact_four
#print axioms exact_five_last_four
#print axioms first228_no_prefix1741314
end N228RootPrefix1741314
''']
(OUT/'Basic.lean').write_text(''.join(text))
packet={'status':'PREPARED_SOURCE_ONLY_NO_GATES_OR_LIVE_CUT',
        'generator_sha256':sha(__file__),'result_sha256':sha(HERE/'result.json'),
        'journal_sha256':sha(HERE/'transition_journal.jsonl'),'new_transition_evaluations_by_generator':0,
        'completed_once_probe_evaluations':914,'original_queries':0,'compiler_invocations':0,
        'source_hashes':{str(p.relative_to(HERE)):sha(p) for p in sorted(OUT.glob('*.lean'))},
        'groups':[{'label':l,'origin_mask':m,'stop':s,'checked_suffix_namespace':'N228RootPrefix'+n,
                   'counts':list(map(len,layers[l]))} for l,m,s,n in groups],
        'exact_index_binding':binding,'maximum_finite_check_rows':24,
        'additional_short_word_check':'One direct initial certificate for fifth4 into saved Middle phase1; no forward probe.',
        'all_width_composition':'Four-cell closing border; five-cell last4 and saved opening chain; six-or-more StrictEven with remaining11..17 and checked1418.',
        'lap_roots':[0,76,152],'whole_root_equivalence_from_phase0_alias_claimed':False,
        'formal_endpoint':'N228RootPrefix1741314.first228_no_prefix1741314'}
(HERE/'prepared_manifest.json').write_text(json.dumps(packet,indent=2,sort_keys=True)+'\n')
print(json.dumps({'manifest_sha256':sha(HERE/'prepared_manifest.json'),'sources':packet['source_hashes'],
                  'paired_indices':sum(len(x['indices']) for x in binding),'finite_blocks':sum((len(x['indices'])+23)//24 for x in binding)}))
