from pathlib import Path
import hashlib,json
ROOT=Path(__file__).resolve().parent;OUT=ROOT/'source/P196/W20ScalarT240';OUT.mkdir(parents=True,exist_ok=True)
prior=ROOT.parent/'checkpoint262/source/P196/W20ScalarT240'
old=(prior/'Terminal9FourElevenProfileAlgebra.lean').read_text()
head=old[:old.index('def ElevenResult')].replace('Terminal9FourElevenProfile','Terminal9FourTenProfile').replace('[5,12,14,11,p.val]','[5,12,14,10,p.val]')
gate='''def TenResult (p a : Nat) : Prop :=
  ((p=1 ∨ p=3 ∨ p=15) ∧ a=1) ∨
  ((p=4 ∨ p=6 ∨ p=9 ∨ p=11) ∧ a=0) ∨ p=8

def TenGate (p : Fin 19) (a b c d e f g h i : Fin 2) : Prop :=
  Terminal9FourNineSmall.highTwo (row11 p a b) 3 c.val=0 →
  Terminal9FourNineSmall.highTwo (row13 p a b c d) 2 e.val=0 →
  Terminal9FourNineSmall.highTwo (row15 p a b c d e f) 2 g.val=1 →
  Terminal9FourFourteenSmall.Selection ((row17 p a b c d e f g h).getD 1 0)
    (((row17 p a b c d e f g h).getD 2 0+i.val)/10) → TenResult p.val a.val

noncomputable instance (p : Fin 19) (a b c d e f g h i : Fin 2) :
    Decidable (TenGate p a b c d e f g h i) := by
  unfold TenGate TenResult Terminal9FourFourteenSmall.Selection
  infer_instance

'''
cases=''
for p in range(19):
    cases+=f'theorem at_{p} : ∀ a b c d e f g h i : Fin 2, TenGate {p} a b c d e f g h i := by\n'
    if p==8:
        cases+='  intro a b c d e f g h i _ _ _ _\n  exact Or.inr (Or.inr rfl)\n\n'
    else:
        cases+='  decide +kernel\n\n'
dispatch='''theorem ten_certificate (p : Fin 19) (a b c d e f g h i : Fin 2) :
    TenGate p a b c d e f g h i := by
  have hbound : p.val<19 := p.isLt
  have hp : '''+' ∨ '.join(f'p.val={p}' for p in range(19))+' := by omega\n  rcases hp with '+' | '.join('hp' for _ in range(19))+'\n'
for p in range(19):
    dispatch+=f'''  · have eq : p=({p} : Fin 19) := Fin.ext hp
    subst p
    exact at_{p} a b c d e f g h i
'''
alg=head+gate+cases+dispatch+'\n'+''.join(f'#print axioms at_{p}\n' for p in range(19))+'#print axioms ten_certificate\nend W20ScalarT240.Terminal9FourTenProfile\n'
(OUT/'Terminal9FourTenProfileAlgebra.lean').write_text(alg)
act=(prior/'Terminal9FourElevenProfileActual.lean').read_text().replace('Terminal9FourElevenProfile','Terminal9FourTenProfile').replace('caps_phase9_5121411_selected_fifth_profile','caps_phase9_5121410_fifth_profile').replace('ElevenResult','TenResult').replace('[5,12,14,11,p]','[5,12,14,10,p]')
act=act.replace('(p : Nat) (hp : p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=12 ∨ p=13)','(p : Nat)')
moving=Path('semantic_pending/moving_column_dual_trap/source/P196/W20ScalarT240/MovingColumnDualTrap.lean').read_text()
helper=moving[moving.index('private theorem getD_bound'):moving.index('private theorem destination_bound')]
act=act.replace('private theorem actual_edge',helper+'private theorem actual_edge')
bound='''  have edge9 := actual_edge width rows hc (base+9) (by omega)
  obtain ⟨_len9,_len10,bound9,_ports⟩ := edge_ports width (base+9)
    (rows.getD (base+9) []) (rows.getD ((base+9+1)%240) []) edge9
  have pbound : p≤18 := by
    have h := getD_bound (rows.getD (base+9) []) bound9 4
    have v := congrArg (fun q : List Nat => q.getD 4 0) hentry
    dsimp only at v
    rw [take_getD _ 5 4 (by decide)] at v
    rw [v] at h
    exact h
'''
act=act.replace('  let P : Fin 19 := ⟨p,by omega⟩',bound+'  let P : Fin 19 := ⟨p,by omega⟩')
act=act.replace('eleven_certificate P a b c d e f g h i hp','ten_certificate P a b c d e f g h i')
(OUT/'Terminal9FourTenProfileActual.lean').write_text(act)
for name in ('Terminal9FourTenProfileAlgebra','Terminal9FourTenProfileActual'):
    p=OUT/(name+'.lean');b=p.read_bytes();print(json.dumps({'module':name,'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}))
