from pathlib import Path
import ast,hashlib,json,re
P=Path(__file__).resolve().parent
m='SeventeenOneU26OneOne36High37';name='same_u26_one_zero_return_one36_high37'
parent=Path('/home/agent/audit-seventeen-one-u26-one-zero35-transitions36-0001')
old=(parent/'SeventeenOneU26OneZero35Transitions36.lean').read_text()
oldhead=json.loads((parent/'PUBLIC_TYPES.json').read_text())['complete_source_header']
prefix=oldhead[:oldhead.index(' :\n    U 28')].replace('theorem same_u26_one_nine_zero_return_or_exit36','theorem '+name)
auditold=(parent/'SeventeenOneU26OneZero35Transitions36Audit.lean').read_text()
args=re.search(r'\.same_u26_one_nine_zero_return_or_exit36 (.*?)\n#print',auditold,re.S).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('private theorem one_bit_small')]
rows=[]
for u in range(19):
 for a in range(2):
  for b in range(2):
   for c in range(2):
    t=u%10+(u+a)%10;r=(t+1)%10+(t+b)%10;q=r%10+(r+c)%10
    if u>=9 and (u+a)//10==1 and (t+b)//10==1 and (r+c)//10==1 and q not in [2,7,11]:rows.append([u,t,r,q,a,b,c])
assert len(rows)==12
def rowprop(names):return ' ∨\n      '.join('('+' ∧ '.join(f'{v}={n}' for v,n in zip(names,r))+')' for r in rows)
privates='''private def Rows12 (u t r q a b c : Nat) : Prop :=
      '''+rowprop(['u','t','r','q','a','b','c'])+'''

private theorem finite_rows : ∀ (u : Fin 19) (a b c : Fin 2),
    let t := u.val%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := r%10+(r+c.val)%10
    9≤u.val → (u.val+a.val)/10=1 → (t+b.val)/10=1 → (r+c.val)/10=1 →
    q≠2 → q≠7 → q≠11 → Rows12 u.val t r q a.val b.val c.val := by
  unfold Rows12
  decide

private theorem actual_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1) (hl : 9≤u)
    (hU : (u+a)/10=1) (hT : (t+b)/10=1) (hR : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) (q2 : q≠2) (q7 : q≠7) (q11 : q≠11) :
    Rows12 u t r q a b c := by
  subst t r q
  exact finite_rows ⟨u,Nat.lt_succ_of_le hu⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ hl hU hT hR q2 q7 q11

private theorem large_of_rows (u t r q a b c : Nat) (h : Rows12 u t r q a b c) :
    u=17 ∨ u=18 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first | exact Or.inl h.1 | exact Or.inr h.1

private theorem same_incoming_port (p u : Nat) (hp : p≤9)
    (hu : u=17 ∨ u=18) (he : u=(p+1)%10+9) :
    p+10=u ∧ (p=7 ∨ p=8) := by
  have hn : p≠9 := by
    intro h
    rw [h] at he
    rcases hu with h17 | h18 <;> omega
  have hs : p+1<10 := by omega
  rw [Nat.mod_eq_of_lt hs] at he
  constructor
  · omega
  · rcases hu with h17 | h18
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private theorem zero_seven_eight_transfer (a low alpha beta delta p : Nat)
    (hp : p=7 ∨ p=8) (h : CarryTransfer 0 a low alpha beta delta p) :
    a=p+9*beta ∧ low=beta := by
  rcases h with h | h | h
  · exact ⟨by simpa only [Nat.add_zero] using h.1,h.2⟩
  · have he := h.2.2.2.2.2
    omega
  · have he := h.2.2.2.2.2
    rcases hp with p7 | p8 <;> omega

'''
header=prefix+''' :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 → U 35=9 →
    Q U L 35=0 → Q U L 36=1 →
    39≤V ∧ 41≤L ∧ P 37+10=U 37 ∧ (P 37=7 ∨ P 37=8) ∧
    A 37=P 37+9*carry A (V-37) ∧ carry A 38=carry A (V-37) ∧ carry P 38=0 ∧
    ('''+rowprop(['U 37','T U L 37','R U L 37','Q U L 37','carry U (L-38)','carry (T U L) (L-38)','carry (R U L) (L-38)'])+''')'''
proof=''' := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one
  obtain ⟨_v37,_l39,_p35,_a35,_al36,_t35,_r35,_qc,returns,_exits⟩ :=
    same_u26_one_nine_zero_return_or_exit36 '''+args+''' u28 u29 u31 p31 u32 q32 u33 u35
  obtain ⟨v38,_l40,p36,a36,al37,pl37,ph37,_u36,_t36,_r36,qeq36,_qb36,
    ul37,tl37,rl37,uh37,th37,_ql36,_b36,_bl36,_cl36,future37⟩ := returns q35zero
  have h37V : 37<V := by omega
  have h37W : 37<W := by omega
  have h37L : 37<L := by omega
  have h37P : 37<W+1 := by omega
  have rh37 : carry (R U L) (L-37)=1 := qeq36.symm.trans q36one
  have pbound : P 37≤9 := by
    have he := row_high P W 37 hP h37W
    rw [ph37] at he
    omega
  have pe : U 37=(P 37+1)%10+9 := by
    have he := row_grow P W 36 hP h37W hGrowP
    rw [hPU 37 h37P,p36,pl37,ph37] at he
    exact he
  have lower : 9≤U 37 := by omega
  have ab := row_bit U L (L-38) hU (Nat.sub_le _ _)
  have bb := row_bit (T U L) L (L-38) hT (Nat.sub_le _ _)
  have cb := row_bit (R U L) L (L-38) hR (Nat.sub_le _ _)
  have uh : (U 37+carry U (L-38))/10=1 := by
    simpa only [uh37] using (row_high U L 37 hU h37L).symm
  have th : (T U L 37+carry (T U L) (L-38))/10=1 := by
    simpa only [th37] using (row_high (T U L) L 37 hT h37L).symm
  have rh : (R U L 37+carry (R U L) (L-38))/10=1 := by
    simpa only [rh37] using (row_high (R U L) L 37 hR h37L).symm
  have et : T U L 37=U 37%10+(U 37+carry U (L-38))%10 := by
    simpa only [T,ul37,Nat.add_zero] using row_ng U L 37 hU h37L hcU
  have er : R U L 37=(T U L 37+1)%10+(T U L 37+carry (T U L) (L-38))%10 := by
    simpa only [R,tl37] using row_ng (T U L) L 37 hT h37L hcT
  have eq : Q U L 37=R U L 37%10+(R U L 37+carry (R U L) (L-38))%10 := by
    simpa only [Q,rl37,Nat.add_zero] using row_ng (R U L) L 37 hR h37L hcR
  have future := future37 q36one
  have rows := actual_rows _ _ _ _ _ _ _ (hU.2.2.1 37 h37L) ab bb cb lower uh th rh et er eq
    future.1 future.2.1 future.2.2.1
  have large := large_of_rows _ _ _ _ _ _ _ rows
  obtain ⟨pport,pcases⟩ := same_incoming_port _ _ pbound large pe
  have mat : Matched A V 36 0 := ⟨by simpa only [Nat.zero_add] using a36,al37⟩
  have tr := same_matched_ancestor_transfer A P V 36 0 hA h37V hGrowA hAP (by decide) mat
  obtain ⟨a37,al38⟩ := zero_seven_eight_transfer _ _ _ _ _ _ pcases tr
  have v39 : 39≤V := by
    have hi := matched_successor_interior A V 37 h37V hA0 hGrowA al38
    omega
  have l41 : 41≤L := by omega
  have pl38 : carry P 38=0 := by
    rw [row_low P 37,pl37]
    rcases pcases with p7 | p8
    · rw [p7]
    · rw [p8]
  exact ⟨v39,l41,pport,pcases,a37,al38,pl38,rows⟩
'''
source='''import SeventeenOneU26OneZero35Transitions36
namespace P196.Research.SeventeenOneU26OneOne36High37
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneZero35Transitions36
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+privates+header+proof+'\n#print axioms '+name+'\nend P196.Research.SeventeenOneU26OneOne36High37\n'
audit='''import SeventeenOneU26OneOne36High37
namespace P196.Research.SeventeenOneU26OneOne36High37Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.SeventeenOneU26OneOne36High37.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.SeventeenOneU26OneOne36High37Audit\n'
(P/(m+'.lean')).write_text(source);(P/(m+'Audit.lean')).write_text(audit)
(P/'PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name),'twelve_correlated_rows':rows},indent=2)+'\n')
(P/'SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Full SAME U26=1 history and the existing zero-return guards, additionally Q35=0 and Q36=1, force U37=17 or18 with twelve exact correlated U/T/R/Q rows, SAME P37=7 or8, matched A37 and V>=39/L>=41.','whole_branch_exclusion':False,'unconditional_return':False,'full_original_consumer_edited':False},indent=2)+'\n')
runner=(parent/'verify_three_stages.py').read_text();deps={}
for n in ast.parse(runner).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
r=json.loads((parent/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
path=str(parent/'SeventeenOneU26OneZero35Transitions36.olean');assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==r['object']['sha256'];deps[path]=r['object']['sha256']
runner=runner.replace("module = 'SeventeenOneU26OneZero35Transitions36'","module = '"+m+"'")
start=runner.index('dependency_objects = ');end=runner.index('\nfor path, expected',start)
runner=runner[:start]+'dependency_objects = '+repr(deps)+runner[end:]
start=runner.index("env['LEAN_PATH'] = ");end=runner.index("\nenv['LD_LIBRARY_PATH']",start)
paths=sorted(set(str(Path(x).parent) for x in deps))
runner=runner[:start]+"env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(paths)+", str(foundation_root), str(runtime/'lean4/lib/lean')])"+runner[end:]
(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'dependencies':len(deps),'rows':len(rows)}))
