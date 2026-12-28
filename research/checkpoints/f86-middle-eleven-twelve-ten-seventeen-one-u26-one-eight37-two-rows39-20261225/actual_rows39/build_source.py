from pathlib import Path
import ast,hashlib,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneEight37TwoRows39';name='same_u26_one_zero_return_eight37_two_rows39'
parent=Path('/home/agent/audit-seventeen-one-u26-one-eight37-frame38-0001')
old=(parent/'SeventeenOneU26OneEight37Frame38.lean').read_text();meta=json.loads((parent/'PUBLIC_TYPES.json').read_text());oldhead=meta['complete_source_header']
prefix=oldhead[:oldhead.index(' :\n    U 28')].replace('theorem same_u26_one_zero_return_eight37_frame38','theorem '+name)
args=re.search(r'\.same_u26_one_zero_return_eight37_frame38 (.*?)\n#print',(parent/'SeventeenOneU26OneEight37Frame38Audit.lean').read_text(),re.S).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('private def Rows10')]
privates='''private def TwoRows (u t r q a b c : Nat) : Prop :=
  (u=5 ∧ t=11 ∧ r=4 ∧ q=8 ∧ a=0 ∧ b=1 ∧ c=0) ∨
  (u=6 ∧ t=13 ∧ r=8 ∧ q=17 ∧ a=0 ∧ b=1 ∧ c=1)

private theorem finite_two_rows : ∀ (u : Fin 10) (a b c : Fin 2),
    let t := (u.val+1)%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := r%10+(r+c.val)%10
    (u.val+a.val)/10=0 → (t+b.val)/10=1 → (r+c.val)/10=0 →
    (q=8 ∨ q=17) → TwoRows u.val t r q a.val b.val c.val := by
  unfold TwoRows
  dsimp only
  decide

private theorem two_rows (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (eu : (u+a)/10=0) (et : (t+b)/10=1) (er : (r+c)/10=0)
    (ht : t=(u+1)%10+(u+a)%10)
    (hr : r=(t+1)%10+(t+b)%10) (hq : q=r%10+(r+c)%10)
    (qc : q=8 ∨ q=17) : TwoRows u t r q a b c := by
  have ub : u<10 := by omega
  subst t r q
  exact finite_two_rows ⟨u,ub⟩ ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ eu et er qc

private theorem finite_p : ∀ (p : Fin 19) (d : Fin 2),
    let u := (p.val+1)%10+(p.val+d.val)/10
    (u=5 ∨ u=6) → p.val=4 ∨ p.val=13 ∨ p.val=5 ∨ p.val=14 := by decide

private theorem p_cases (p d k u : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (he : u=(p+1)%10+k) (hu : u=5 ∨ u=6) :
    p=4 ∨ p=13 ∨ p=5 ∨ p=14 := by
  subst k u
  exact finite_p ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hu

private theorem matched_two_port (a low alpha beta delta p : Nat)
    (ha : a≤18) (hx : alpha≤1) (hl : low=(a+alpha)/10)
    (h : CarryTransfer 2 a low alpha beta delta p)
    (hp : p=4 ∨ p=13 ∨ p=5 ∨ p=14) :
    (p=4 ∧ a=2+9*beta ∧ low=beta) ∨ (p=5 ∧ a=3+9*beta ∧ low=beta) := by
  rcases h with h | h | h
  · obtain ⟨he,heLow⟩ := h
    rcases hp with h4 | h13 | h5 | h14 <;> omega
  · have he := h.2.2.2.2.2
    omega
  · have he := h.2.2.2.2.2
    omega

private theorem bit_ten_mod (b : Nat) (hb : b≤1) : (10+b)%10=b := by omega
private theorem small_p_high (p b : Nat) (hp : p=4 ∨ p=5) (hb : b≤1) : (p+b)/10=0 := by omega
'''
header=prefix+''' :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 → U 35=9 →
    Q U L 35=0 → Q U L 36=1 → Q U L 37=8 →
    41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
    carry P (W-39)=0 ∧ carry P 40=0 ∧
    carry U 40=0 ∧ carry (T U L) 40=1 ∧ carry (R U L) 40=0 ∧
    carry (Q U L) 39=0 ∧ nextColumns (Q U L) L 39=9 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 39=9 ∧
    carry (nextColumns (Q U L) L) 39=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 39=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-40)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-40)=1 ∧
    ((P 39=4 ∧ A 39=2+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=5 ∧ T U L 39=11 ∧ R U L 39=4 ∧ Q U L 39=8 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=0) ∨
     (P 39=5 ∧ A 39=3+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=6 ∧ T U L 39=13 ∧ R U L 39=8 ∧ Q U L 39=17 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=1))'''
proof=(P/'PROOF_BODY.lean.txt').read_text().replace('FULL_PARENT_ARGUMENTS',args)
head='''import SeventeenOneU26OneEight37Frame38
namespace P196.Research.SeventeenOneU26OneEight37TwoRows39
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneEight37Frame38
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.OneEightOneFutureFrames
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''
source=head+helpers+privates+header+proof+'\n#print axioms '+name+'\nend P196.Research.SeventeenOneU26OneEight37TwoRows39\n'
audit='''import SeventeenOneU26OneEight37TwoRows39
namespace P196.Research.SeventeenOneU26OneEight37TwoRows39Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.SeventeenOneU26OneEight37TwoRows39.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.SeventeenOneU26OneEight37TwoRows39Audit\n'
(P/(m+'.lean')).write_text(source);(P/(m+'Audit.lean')).write_text(audit)
(P/'PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name),'rows39':[[4,2,5,11,4,8,0,1,0],[5,3,6,13,8,17,0,1,1]],'row_columns':['P39','A39_matched_base','U39','T39','R39','Q39','Uback40','Tback40','Rback40']},indent=2)+'\n')
(P/'SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'The same U26=1 zero-return/Q37=8 actual histories yield two exact column39 rows and SAME A39/P39 frame, V>=41/L>=43 and retained B/C double-nine frame. Conditional branch only; no invariant or full branch closure.'},indent=2)+'\n')
runner=(parent/'verify_three_stages.py').read_text();deps={}
for n in ast.parse(runner).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
r=json.loads((parent/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';path=str(parent/'SeventeenOneU26OneEight37Frame38.olean');assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==r['object']['sha256'];deps[path]=r['object']['sha256']
runner=runner.replace("module = 'SeventeenOneU26OneEight37Frame38'","module = '"+m+"'")
start=runner.index('dependency_objects = ');end=runner.index('\nfor path, expected',start);runner=runner[:start]+'dependency_objects = '+repr(deps)+runner[end:]
start=runner.index("env['LEAN_PATH'] = ");end=runner.index("\nenv['LD_LIBRARY_PATH']",start);paths=sorted(set(str(Path(x).parent) for x in deps))
runner=runner[:start]+"env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(paths)+", str(foundation_root), str(runtime/'lean4/lib/lean')])"+runner[end:]
(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'dependencies':len(deps)}))
