from pathlib import Path
import ast,hashlib,json
P=Path(__file__).resolve().parent
m='MatchedNineZeroTwoStep';name='matched_nine_zero_return_or_exit'
old=Path('/workspace/scratch/audit-seventeen-one-u26-one-nine-zero-frame34-0001/SeventeenOneU26OneNineZeroFrame34.lean').read_text()
helpers=old[old.index('private theorem row_bit'):old.index('private theorem selected_six_nine')]
helpers+=old[old.index('private theorem nine_high_one'):old.index('private theorem sixteen_low')]
helpers+=old[old.index('private theorem small_p'):old.index('private theorem finite_eighteen_r')]
helpers+=old[old.index('private theorem finite_eighteen_r'):old.index('theorem same_u26_one_nine_zero_frame34')]
rows=[]
for a in range(2):
 for b in range(2):
  for c in range(2):
   t=16+a;r=(t+1)%10+(t+b)%10;q=r%10+(r+c)%10
   rows.append((t,r,q,a,b,c))
rowprop=' ∨\n      '.join('('+' ∧ '.join(f'{v}={n}' for v,n in zip(['t','r','q','a','b','c'],row))+')' for row in rows)
scalars='''private theorem bit_small (a : Nat) (ha : a≤1) : a<10 := by omega
private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega

private theorem base_nine_eight (a low alpha beta delta : Nat)
    (hd : delta≤1) (hb : beta=(a+delta)/10)
    (ht : CarryTransfer 9 a low alpha beta delta 8) :
    a=9 ∧ low=1 ∧ beta=0 ∧ delta=0 := by
  rcases ht with h | h | h
  · obtain ⟨he,_⟩ := h
    omega
  · exact ⟨h.1,h.2.2.2.2.1,h.2.2.1,h.2.2.2.1⟩
  · have he := h.2.2.2.2.2
    omega

private def Rows18 (t r q a b c : Nat) : Prop :=
      '''+rowprop+'''

private theorem finite_eighteen_rows : ∀ (a b c : Fin 2),
    let t := 18%10+(18+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    let q := r%10+(r+c.val)%10
    Rows18 t r q a.val b.val c.val := by
  unfold Rows18
  decide

private theorem eighteen_rows (t r q a b c : Nat)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (et : t=18%10+(18+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : Rows18 t r q a b c := by
  subst t r q
  exact finite_eighteen_rows ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩

'''
rowactual=rowprop
for v,z in [('t','T U L (i+2)'),('r','R U L (i+2)'),('q','Q U L (i+2)'),('a','carry U (L-(i+3))'),('b','carry (T U L) (L-(i+3))'),('c','carry (R U L) (L-(i+3))')]:
 rowactual=rowactual.replace(v+'=',z+'=')
header='''theorem matched_nine_zero_return_or_exit
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W=V+1) (hLW : L=W+1) (hi : i<V)
    (hAg : carry A V=1) (hPg : carry P W=1)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hA0 : A 0=9) (hAi : A i=9*carry A (V-i))
    (hAl : carry A (i+1)=carry A (V-i)) (hPi : P i=9)
    (hPl : carry P (i+1)=1) (hPh : carry P (W-(i+1))=0)
    (hU0 : carry U L=0) (hT0 : carry (T U L) L=0) (hR0 : carry (R U L) L=0)
    (hUl : carry U (i+1)=0) (hTl : carry (T U L) (i+1)=1)
    (hRl : carry (R U L) (i+1)=0)
    (hUh : carry U (L-(i+1))=1) (hTh : carry (T U L) (L-(i+1))=1)
    (_hRh : carry (R U L) (L-(i+1))=0) (hUn : U (i+1)=9) :
    i+2<V ∧ P (i+1)=9 ∧ A (i+1)=9+9*carry A (V-(i+1)) ∧
    carry A (i+2)=carry A (V-(i+1)) ∧
    T U L (i+1)=9 ∧ R U L (i+1)=0 ∧
    (Q U L (i+1)=0 ∨ Q U L (i+1)=1) ∧
    (Q U L (i+1)=0 →
      i+3<V ∧ P (i+2)=9 ∧ A (i+2)=9*carry A (V-(i+2)) ∧
      carry A (i+3)=carry A (V-(i+2)) ∧
      carry P (i+3)=1 ∧ carry P (W-(i+3))=0 ∧
      U (i+2)=9 ∧ T U L (i+2)=9 ∧ R U L (i+2)=0 ∧
      Q U L (i+2)=carry (R U L) (L-(i+3)) ∧ Q U L (i+2)≤1 ∧
      carry U (i+3)=0 ∧ carry (T U L) (i+3)=1 ∧ carry (R U L) (i+3)=0 ∧
      carry U (L-(i+3))=1 ∧ carry (T U L) (L-(i+3))=1) ∧
    (Q U L (i+1)=1 →
      P (i+2)=8 ∧ A (i+2)=9 ∧ carry A (i+3)=1 ∧
      carry A (V-(i+2))=0 ∧ carry A (V-(i+3))=0 ∧
      carry P (i+3)=0 ∧ carry P (W-(i+3))≤1 ∧ U (i+2)=18 ∧
      ('''+rowactual+'''))'''
proof=(P/'PROOF_BODY.lean.txt').read_text()
source='''import ComplementaryNineSevenPorts
namespace P196.Research.MatchedNineZeroTwoStep
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

'''+helpers+scalars+header+proof+'\n#print axioms '+name+'\nend P196.Research.MatchedNineZeroTwoStep\n'
args='A P U V W L i hA hP hU hT hR hWV hLW hi hAg hPg hAP hPU hA0 hAi hAl hPi hPl hPh hU0 hT0 hR0 hUl hTl hRl hUh hTh _hRh hUn'
audit='''import MatchedNineZeroTwoStep
namespace P196.Research.MatchedNineZeroTwoStepAudit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
set_option autoImplicit false
set_option Elab.async false
'''+header.replace('theorem '+name,'theorem audit_'+name)+' :=\n  P196.Research.MatchedNineZeroTwoStep.'+name+' '+args+'\n#print axioms audit_'+name+'\nend P196.Research.MatchedNineZeroTwoStepAudit\n'
P.joinpath(m+'.lean').write_text(source);P.joinpath(m+'Audit.lean').write_text(audit)
P.joinpath('PUBLIC_TYPES.json').write_text(json.dumps({'complete_source_header':header,'complete_literal_audit_header':header.replace('theorem '+name,'theorem audit_'+name),'eight_incoming_exit_rows':rows},indent=2)+'\n')
P.joinpath('SOURCE_SCOPE.json').write_text(json.dumps({'schema':1,'status':'UNCOMPILED_PREPARATION','scope':'Uniform SAME matched-base0/P=9 return-or-exit after an explicit following U=9 guard. Qnext=0 forces a two-step return with the following Q at most1; Qnext=1 forces a left-wrap A=9, P=8, U=18 exit with eight incoming rows. Future smallness is not used by this generic component.','unconditional_nine_propagation':False,'whole_branch_exclusion':False,'current_full_consumer_edited':False},indent=2)+'\n')
runner=Path('/workspace/scratch/audit-complementary-nine-seven-ports-0001/verify_three_stages.py').read_text()
deps={}
for n in ast.parse(runner).body:
 if isinstance(n,ast.Assign) and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=='dependency_objects':deps=ast.literal_eval(n.value)
path='/workspace/scratch/audit-complementary-nine-seven-ports-0001/ComplementaryNineSevenPorts.olean'
deps[path]=hashlib.sha256(Path(path).read_bytes()).hexdigest()
runner=runner.replace("module = 'ComplementaryNineSevenPorts'","module = '"+m+"'")
start=runner.index('dependency_objects = ');end=runner.index('\nfor path, expected',start)
runner=runner[:start]+'dependency_objects = '+repr(deps)+runner[end:]
start=runner.index("env['LEAN_PATH'] = ");end=runner.index("\nenv['LD_LIBRARY_PATH']",start)
paths=sorted(set(str(Path(x).parent) for x in deps))
runner=runner[:start]+"env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(paths)+", str(foundation_root), str(runtime/'lean4/lib/lean')])"+runner[end:]
runner=runner.replace('len(groups)==6','len(groups)==2')
P.joinpath('verify_three_stages.py').write_text(runner)
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'dependencies':len(deps),'rows':len(rows)}))
