from pathlib import Path
import ast,hashlib,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneTenRows37';name='same_u26_one_zero_return_one36_ten_rows37'
parent=Path('/home/agent/audit-seventeen-one-u26-one-one36-high37-0001')
old=(parent/'SeventeenOneU26OneOne36High37.lean').read_text();meta=json.loads((parent/'PUBLIC_TYPES.json').read_text());oldhead=meta['complete_source_header']
prefix=oldhead[:oldhead.index(' :\n    U 28')].replace('theorem same_u26_one_zero_return_one36_high37','theorem '+name)
args=re.search(r'\.same_u26_one_zero_return_one36_high37 (.*?)\n#print',(parent/'SeventeenOneU26OneOne36High37Audit.lean').read_text(),re.S).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('private def Rows12')]
rows=meta['twelve_correlated_rows'];ten=[r for r in rows if r[3]!=6 and not(r[0]==18 and r[3]==9)];assert len(ten)==10
def rowprop(rs,names):return ' ∨\n      '.join('('+' ∧ '.join(f'{v}={n}' for v,n in zip(names,r))+')' for r in rs)
names=['u','t','r','q','a','b','c'];disj=' | '.join(['h']*12)
privates='''private def Rows12 (u t r q a b c : Nat) : Prop :=
      '''+rowprop(rows,names)+'''
private def Rows10 (u t r q a b c : Nat) : Prop :=
      '''+rowprop(ten,names)+'''

private theorem select_six (u t r q a b c : Nat) (h : Rows12 u t r q a b c) (hq : q=6) :
    u=18 ∧ t=16 ∧ r=13 ∧ a=0 ∧ b=0 ∧ c=0 := by
  rcases h with '''+disj+'''
  all_goals rcases h with ⟨hu,ht,hr,hq0,ha,hb,hc⟩
  all_goals subst u t r q a b c
  all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | omega

private theorem select_eighteen_nine (u t r q a b c : Nat) (h : Rows12 u t r q a b c)
    (hu : u=18) (hq : q=9) : t=16 ∧ r=14 ∧ a=0 ∧ b=1 ∧ c=1 := by
  rcases h with '''+disj+'''
  all_goals rcases h with ⟨hu0,ht,hr,hq0,ha,hb,hc⟩
  all_goals subst u t r q a b c
  all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl⟩ | omega

private theorem prune_rows (u t r q a b c : Nat) (h : Rows12 u t r q a b c)
    (h6 : q≠6) (h9 : u=18 → q≠9) : Rows10 u t r q a b c := by
  rcases h with '''+disj+'''
  all_goals rcases h with ⟨hu,ht,hr,hq,ha,hb,hc⟩
  all_goals subst u t r q a b c
  all_goals first | exact False.elim (h6 rfl) | exact False.elim (h9 rfl rfl) | (unfold Rows10; decide)

private theorem base_eight_lower (a low alpha beta delta p : Nat)
    (ha : a≤18) (hx : alpha≤1) (hl : low=(a+alpha)/10)
    (h : CarryTransfer 8 a low alpha beta delta p) : 7≤p := by
  rcases h with h | h | h
  · obtain ⟨he,hb⟩ := h
    have bc : beta=0 ∨ beta=1 := by omega
    rcases bc with b0 | b1 <;> omega
  · have he := h.2.2.2.2.2
    omega
  · have he := h.2.2.2.2.2
    omega

private theorem finite_port : ∀ (p : Fin 19) (d : Fin 2),
    let k := (p.val+d.val)/10
    let u := p.val%10+8+k
    7≤p.val → u≤9 → p.val=10 ∧ k=1 ∧ u=9 := by decide

private theorem incoming_port (p d k u : Nat) (hp : p≤18) (hd : d≤1)
    (hk : k=(p+d)/10) (he : u=p%10+8+k) (hl : 7≤p) (hu : u≤9) :
    p=10 ∧ k=1 ∧ u=9 := by
  subst k u
  exact finite_port ⟨p,Nat.lt_succ_of_le hp⟩ ⟨d,Nat.lt_succ_of_le hd⟩ hl hu

private theorem bit_eight_small (b : Nat) (hb : b≤1) : 8+b<10 := by omega
private theorem nine_high_zero (b : Nat) (hb : b≤1) (he : 0=(9+b)/10) : b=0 := by omega
private theorem nine_high_one (b : Nat) (hb : b≤1) (he : 1=(9+b)/10) : b=1 := by omega
private theorem zero_high_one_impossible (b : Nat) (hb : b≤1) (he : 1=(0+b)/10) : False := by omega

'''
header=prefix+''' :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 → U 35=9 →
    Q U L 35=0 → Q U L 36=1 →
    39≤V ∧ 41≤L ∧ P 37+10=U 37 ∧ (P 37=7 ∨ P 37=8) ∧
    A 37=P 37+9*carry A (V-37) ∧ carry A 38=carry A (V-37) ∧ carry P 38=0 ∧
    Q U L 37≠6 ∧ (U 37=18 → Q U L 37≠9) ∧
    ('''+rowprop(ten,['U 37','T U L 37','R U L 37','Q U L 37','carry U (L-38)','carry (T U L) (L-38)','carry (R U L) (L-38)'])+''')'''
proof=(P/'PROOF_BODY.lean.txt').read_text().replace('FULL_PARENT_ARGUMENTS',args)
source='''import SeventeenOneU26OneOne36High37
import OneSixNineFutureExclusion
namespace P196.Research.SeventeenOneU26OneTenRows37
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneOne36High37
open P196.Research.SeventeenOneU26OneZero35Transitions36
open P196.Research.NineMatchedAncestorPorts
open P196.Research.OneSixNineFutureExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+privates+header+proof+'\n#print axioms '+name+'\nend P196.Research.SeventeenOneU26OneTenRows37\n'
audit='''import SeventeenOneU26OneTenRows37
namespace P196.Research.SeventeenOneU26OneTenRows37Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.SeventeenOneU26OneTenRows37.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.SeventeenOneU26OneTenRows37Audit\n'
(P/(m+'.lean')).write_text(source);(P/(m+'Audit.lean')).write_text(audit)
(P/'PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name),'ten_correlated_rows':ten},indent=2)+'\n')
(P/'SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Full SAME U26=1 zero-return history with Q36=1: future1/6/9 obstruction excludes Q37=6; the actual matched base8 ancestor excludes U37=18,Q37=9. Ten full correlated rows remain, with the original V>=39/L>=41 and SAME A37/P37 frame.','whole_branch_exclusion':False,'unconditional_return':False,'full_original_consumer_edited':False},indent=2)+'\n')
runner=(parent/'verify_three_stages.py').read_text();deps={}
for n in ast.parse(runner).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
for d,mm in [(parent,'SeventeenOneU26OneOne36High37'),(Path('/home/agent/audit-one-six-nine-future-exclusion-0001'),'OneSixNineFutureExclusion')]:
 r=json.loads((d/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';path=str(d/(mm+'.olean'));assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==r['object']['sha256'];deps[path]=r['object']['sha256']
runner=runner.replace("module = 'SeventeenOneU26OneOne36High37'","module = '"+m+"'")
start=runner.index('dependency_objects = ');end=runner.index('\nfor path, expected',start);runner=runner[:start]+'dependency_objects = '+repr(deps)+runner[end:]
start=runner.index("env['LEAN_PATH'] = ");end=runner.index("\nenv['LD_LIBRARY_PATH']",start);paths=sorted(set(str(Path(x).parent) for x in deps))
runner=runner[:start]+"env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(paths)+", str(foundation_root), str(runtime/'lean4/lib/lean')])"+runner[end:]
(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'dependencies':len(deps),'rows':len(ten)}))
