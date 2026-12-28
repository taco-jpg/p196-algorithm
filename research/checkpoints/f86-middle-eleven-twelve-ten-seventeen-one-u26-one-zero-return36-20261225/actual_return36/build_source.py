from pathlib import Path
import ast,hashlib,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneZero35Transitions36';name='same_u26_one_nine_zero_return_or_exit36'
parent=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine-zero-frame34-0001')
old=(parent/'SeventeenOneU26OneNineZeroFrame34.lean').read_text()
oldhead=json.loads((parent/'PUBLIC_TYPES.json').read_text())['complete_source_header']
prefix=oldhead[:oldhead.index(' :\n    U 28')].replace('theorem same_u26_one_nine_zero_frame34','theorem '+name)
auditold=(parent/'SeventeenOneU26OneNineZeroFrame34Audit.lean').read_text()
args=re.search(r'\.same_u26_one_nine_zero_frame34 (.*?)\n#print',auditold,re.S).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('private theorem base_nine_transfer_scalar')]
rows=json.loads(Path('/workspace/scratch/audit-matched-nine-zero-two-step-0001/PUBLIC_TYPES.json').read_text())['eight_incoming_exit_rows']
six=[r for r in rows if r[2] not in [7,11]];assert len(six)==6
def rowprop(rs,names):return ' ∨\n      '.join('('+' ∧ '.join(f'{v}={n}' for v,n in zip(names,r))+')' for r in rs)
generic=['t','r','q','a','b','c']
actual=['T U L 36','R U L 36','Q U L 36','carry U (L-37)','carry (T U L) (L-37)','carry (R U L) (L-37)']
privates='''private theorem one_bit_small (b : Nat) (hb : b≤1) : 1+b<10 := by omega
private theorem three_bit_small (b : Nat) (hb : b≤1) : 3+b<10 := by omega
private theorem pair_small (a b : Nat) (ha : a≤1) (hb : b≤1) : a+b<10 := by omega
private theorem bit_small (b : Nat) (hb : b≤1) : b<10 := by omega
private def Rows8 (t r q a b c : Nat) :=
      '''+rowprop(rows,generic)+'''
private def Rows6 (t r q a b c : Nat) :=
      '''+rowprop(six,generic)+'''
private theorem six_of_eight (t r q a b c : Nat)
    (h : Rows8 t r q a b c) (h7 : q≠7) (h11 : q≠11) : Rows6 t r q a b c := by
  rcases h with h | h | h | h | h | h | h | h <;>
    rcases h with ⟨ht,hr,hq,ha,hb,hc⟩ <;> subst t r q a b c <;>
    first | exact False.elim (h7 rfl) | exact False.elim (h11 rfl) | (unfold Rows6; decide)

'''
header=prefix+''' :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 → U 35=9 →
    37≤V ∧ 39≤L ∧ P 35=9 ∧ A 35=9+9*carry A (V-35) ∧
    carry A 36=carry A (V-35) ∧ T U L 35=9 ∧ R U L 35=0 ∧
    (Q U L 35=0 ∨ Q U L 35=1) ∧
    (Q U L 35=0 →
      38≤V ∧ 40≤L ∧ P 36=9 ∧ A 36=9*carry A (V-36) ∧
      carry A 37=carry A (V-36) ∧ carry P 37=1 ∧ carry P (W-37)=0 ∧
      U 36=9 ∧ T U L 36=9 ∧ R U L 36=0 ∧ Q U L 36=carry (R U L) (L-37) ∧ Q U L 36≤1 ∧
      carry U 37=0 ∧ carry (T U L) 37=1 ∧ carry (R U L) 37=0 ∧
      carry U (L-37)=1 ∧ carry (T U L) (L-37)=1 ∧
      carry (Q U L) 36=0 ∧ nextColumns (Q U L) L 36=Q U L 36 ∧
      carry (nextColumns (Q U L) L) 36=0 ∧
      carry (nextColumns (nextColumns (Q U L) L) (L+1)) 36=0 ∧
      (Q U L 36=1 → Q U L 37≠2 ∧ Q U L 37≠7 ∧ Q U L 37≠11 ∧ Q U L 37≠16)) ∧
    (Q U L 35=1 →
      P 36=8 ∧ A 36=9 ∧ carry A 37=1 ∧ carry A (V-36)=0 ∧ carry A (V-37)=0 ∧
      carry P 37=0 ∧ U 36=18 ∧ ('''+rowprop(six,actual)+'''))'''
proof=(P/'PROOF_BODY.lean.txt').read_text().replace('FULL_PARENT_ARGUMENTS',args)
source='''import SeventeenOneU26OneNineZeroFrame34
import MatchedNineZeroTwoStep
import OneZeroLowFutureExclusions
namespace P196.Research.SeventeenOneU26OneZero35Transitions36
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneNineZeroFrame34
open P196.Research.MatchedNineZeroTwoStep
open P196.Research.OneZeroLowFutureExclusions
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+privates+header+proof+'\n#print axioms '+name+'\nend P196.Research.SeventeenOneU26OneZero35Transitions36\n'
audit='''import SeventeenOneU26OneZero35Transitions36
namespace P196.Research.SeventeenOneU26OneZero35Transitions36Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.SeventeenOneU26OneZero35Transitions36.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.SeventeenOneU26OneZero35Transitions36Audit\n'
P.joinpath(m+'.lean').write_text(source);P.joinpath(m+'Audit.lean').write_text(audit)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name),'six_incoming_future_exit_rows':six},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Full existing SAME U26=1 history plus the preserved nine-zero frame guards and U35=9. Q35=0 returns at36 with matched A36 base0, U/T/R36=9/9/0, Q36<=1 and zero-low future; Q35=1 exits at36 to P36=8,A36=9,U36=18 and exactly six incoming/future rows.','unconditional_U35_nine':False,'whole_branch_exclusion':False,'full_original_consumer_edited':False},indent=2)+'\n')
runner=(parent/'verify_three_stages.py').read_text();deps={}
for n in ast.parse(runner).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
for dn,mm in [('audit-seventeen-one-u26-one-nine-zero-frame34-0001','SeventeenOneU26OneNineZeroFrame34'),('audit-matched-nine-zero-two-step-0001','MatchedNineZeroTwoStep'),('audit-one-zero-low-future-exclusions-0001','OneZeroLowFutureExclusions')]:
 d=Path('/workspace/scratch')/dn;r=json.loads((d/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
 path=str(d/(mm+'.olean'));assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==r['object']['sha256'];deps[path]=r['object']['sha256']
runner=runner.replace("module = 'SeventeenOneU26OneNineZeroFrame34'","module = '"+m+"'")
start=runner.index('dependency_objects = ');end=runner.index('\nfor path, expected',start)
runner=runner[:start]+'dependency_objects = '+repr(deps)+runner[end:]
start=runner.index("env['LEAN_PATH'] = ");end=runner.index("\nenv['LD_LIBRARY_PATH']",start)
paths=sorted(set(str(Path(x).parent) for x in deps))
runner=runner[:start]+"env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(paths)+", str(foundation_root), str(runtime/'lean4/lib/lean')])"+runner[end:]
P.joinpath('verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'dependencies':len(deps),'six_rows':len(six)}))
