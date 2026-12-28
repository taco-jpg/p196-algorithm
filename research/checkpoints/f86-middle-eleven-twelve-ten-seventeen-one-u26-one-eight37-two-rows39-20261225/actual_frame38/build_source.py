from pathlib import Path
import ast,hashlib,json,re
P=Path(__file__).resolve().parent;m='SeventeenOneU26OneEight37Frame38';name='same_u26_one_zero_return_eight37_frame38'
parent=Path('/home/agent/audit-seventeen-one-u26-one-tenrows37-0001')
old=(parent/'SeventeenOneU26OneTenRows37.lean').read_text();meta=json.loads((parent/'PUBLIC_TYPES.json').read_text());oldhead=meta['complete_source_header']
prefix=oldhead[:oldhead.index(' :\n    U 28')].replace('theorem same_u26_one_zero_return_one36_ten_rows37','theorem '+name)
args=re.search(r'\.same_u26_one_zero_return_one36_ten_rows37 (.*?)\n#print',(parent/'SeventeenOneU26OneTenRows37Audit.lean').read_text(),re.S).group(1)
helpers=old[old.index('private theorem row_bit'):old.index('private def Rows12')]
rowsdef=old[old.index('private def Rows10'):old.index('private theorem select_six')]
incoming=old[old.index('private theorem base_eight_lower'):old.index('theorem same_u26_one_zero_return_one36_ten_rows37')]
selector='''private theorem select_eight (u t r q a b c : Nat) (h : Rows10 u t r q a b c) (hq : q=8) :
    u=18 ∧ t=16 ∧ r=14 ∧ a=0 ∧ b=1 ∧ c=0 := by
  rcases h with h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨hu,ht,hr,hq0,ha,hb,hc⟩
  all_goals subst u t r q a b c
  all_goals first | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | omega

private theorem base_eight_ten_matched (a low alpha beta delta : Nat)
    (h : CarryTransfer 8 a low alpha beta delta 10) : a=2+9*beta ∧ low=beta := by
  rcases h with h | h | h
  · obtain ⟨he,hl⟩ := h
    exact ⟨by omega,hl⟩
  · have he := h.2.2.2.2.2
    omega
  · have he := h.2.2.2.2.2
    omega

'''
header=prefix+''' :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 → U 35=9 →
    Q U L 35=0 → Q U L 36=1 → Q U L 37=8 →
    40≤V ∧ 42≤L ∧ P 37=8 ∧ P 38=10 ∧
    A 38=2+9*carry A (V-38) ∧ carry A 39=carry A (V-38) ∧ carry P 39=1 ∧
    U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
    carry U 39=1 ∧ carry (T U L) 39=1 ∧ carry (R U L) 39=0 ∧
    carry U (L-39)=0 ∧ carry (T U L) (L-39)=1 ∧ carry (R U L) (L-39)=0 ∧
    carry (Q U L) 38=0 ∧ nextColumns (Q U L) L 38=9 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 38=9 ∧
    carry (nextColumns (Q U L) L) 38=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 38=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-39)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-39)=1'''
proof=(P/'PROOF_BODY.lean.txt').read_text().replace('FULL_PARENT_ARGUMENTS',args)
head='''import SeventeenOneU26OneTenRows37
import OneEightOneFutureFrames
import OneEightExcludesTwo
namespace P196.Research.SeventeenOneU26OneEight37Frame38
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneTenRows37
open P196.Research.SeventeenOneU26OneZero35Transitions36
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.OneEightOneFutureFrames
open P196.Research.OneEightExcludesTwo
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''
source=head+helpers+rowsdef+incoming+selector+header+proof+'\n#print axioms '+name+'\nend P196.Research.SeventeenOneU26OneEight37Frame38\n'
audit='''import SeventeenOneU26OneEight37Frame38
namespace P196.Research.SeventeenOneU26OneEight37Frame38Audit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.SeventeenOneU26OneEight37Frame38.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.SeventeenOneU26OneEight37Frame38Audit\n'
(P/(m+'.lean')).write_text(source);(P/(m+'Audit.lean')).write_text(audit)
(P/'PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name)},indent=2)+'\n')
(P/'SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'The unchanged full SAME U26=1 zero-return history, selecting Q37=8 among the checked ten rows, gives exact P38=10, matched A38 base2, U/T/R/Q38=9/9/0/1, width V>=40/L>=42 and the actual B/C double-nine frame. No other branch or full original consumer is changed.','branch_exclusion':False,'self_propagating_invariant':False},indent=2)+'\n')
runner=(parent/'verify_three_stages.py').read_text();deps={}
for n in ast.parse(runner).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
for d,mm in [(parent,'SeventeenOneU26OneTenRows37'),(Path('/home/agent/audit-one-eight-one-future-frames-0001'),'OneEightOneFutureFrames'),(Path('/home/agent/audit-one-eight-excludes-two-0001'),'OneEightExcludesTwo')]:
 r=json.loads((d/'LEAN_VERIFICATION.json').read_text());assert r['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';path=str(d/(mm+'.olean'));assert hashlib.sha256(Path(path).read_bytes()).hexdigest()==r['object']['sha256'];deps[path]=r['object']['sha256']
runner=runner.replace("module = 'SeventeenOneU26OneTenRows37'","module = '"+m+"'")
start=runner.index('dependency_objects = ');end=runner.index('\nfor path, expected',start);runner=runner[:start]+'dependency_objects = '+repr(deps)+runner[end:]
start=runner.index("env['LEAN_PATH'] = ");end=runner.index("\nenv['LD_LIBRARY_PATH']",start);paths=sorted(set(str(Path(x).parent) for x in deps))
runner=runner[:start]+"env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(paths)+", str(foundation_root), str(runtime/'lean4/lib/lean')])"+runner[end:]
(P/'verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'dependencies':len(deps)}))
