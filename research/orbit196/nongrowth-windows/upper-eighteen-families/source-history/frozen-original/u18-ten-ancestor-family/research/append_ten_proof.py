from pathlib import Path
import json
r=Path(__file__).resolve().parent.parent
p=r/'U18TenAncestor.lean';body=p.read_text();assert not body.rstrip().endswith('end P196.Direct196Nongrowth.U18TenAncestor599')
d=json.loads((r/'ten_ancestor_research/ten_family_probe.json').read_text())['rows'][0]['orbit']
body+='''
private theorem copies_pair (a n : Nat) :
    copies [a,a] n = List.replicate (2*n) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [a,a] ++ copies [a,a] n = _
    rw [ih]
    change List.replicate 2 a ++ List.replicate (2*n) a = _
    rw [List.replicate_append_replicate]
    congr 1
    omega

private theorem copies_length (xs : List Nat) (n : Nat) :
    (copies xs n).length = xs.length*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

private theorem join_identification (n : Nat) : b6.word n=a4.word (2*n) := by
  change (⟨[10,7,11] ++
    (List.replicate 7 6 ++ (copies [6,6] n ++ List.replicate 1 6)),some 6⟩ : Word)=
    ⟨[10,7,11] ++ (List.replicate 5 6 ++
      (List.replicate (2*n) 6 ++ List.replicate 3 6)),some 6⟩
  simp only [copies_pair,List.replicate_append_replicate]
  have h : 7+(2*n+1)=5+(2*n+3) := by omega
  rw [h]

def family (n : Nat) : Word := b0.word n

theorem family_shape (n : Nat) : family n =
    ⟨[1,3,0,12,8,7,12,18,12,18] ++ copies [12,18] n,some 12⟩ := by
  simp [family,b0,BlockStrip.word]

def frame (t n : Nat) : Word :=
  match t with
'''
for t in range(6):body+=f'  | {t} => b{t}.word n\n'
for t in range(6,16):body+=f'  | {t} => (stage {t-2}).word (2*n)\n'
body+='  | _ => (stage 14).word (2*n)\n\n'
body+='private theorem frame_step (n t : Nat) (ht : t<16) :\n    Step (frame t n) (frame (t+1) n) := by\n'
body+='  have hh : '+' ∨ '.join(f't={k}' for k in range(16))+' := by omega\n'
body+='  rcases hh with '+' | '.join(['rfl']*16)+'\n'
for t in range(5):body+=f'  · exact block_step b{t} b{t+1} e{t} edge{t} n\n'
body+='  · have h := block_step b5 b6 e5 edge5 n\n    rw [join_identification] at h\n    exact h\n'
for t in range(6,16):body+=f'  · exact stage_step (2*n) {t-2} (by decide)\n'
body+='''
theorem all_rows {n z : Nat} (hz : Represents z (family n)) :
    ∀ t : Nat, t≤16 → Represents (orbit z t) (frame t n) := by
  intro t
  induction t with
  | zero => intro _; exact hz
  | succ t ih =>
    intro ht
    exact step_represents (frame_step n t (by omega)) (ih (by omega))

theorem ten_step_family_reaches_u18 {n z : Nat}
    (hz : Represents z (family n)) : Represents (orbit z 10) (u18 (2*n)) := by
  exact all_rows hz 10 (by decide)

'''
old=(r/'U18WidthProof.lean').read_text()
lo=old.index('private theorem pair_column');hi=old.index('private theorem row_obstruction')
body+=old[lo:hi]
body+='''private theorem row_obstruction (n t : Nat) (ht : t<16) :
    ∃ i, i<(frame t n).pairs.length ∧ 9<(frame t n).pairs.getD i 0 ∧
      1<(frame t n).pairs.length ∧ (frame t n).pairs.getD 1 0≠0 ∧
      (frame t n).pairs.getD 1 0≠11 := by
'''
body+='  have hh : '+' ∨ '.join(f't={k}' for k in range(16))+' := by omega\n'
body+='  rcases hh with '+' | '.join(['rfl']*16)+'\n'
for t in range(16):
 q=d[t]['pairs'];i=next(i for i,x in enumerate(q) if x>9);assert q[1] not in(0,11)
 simp=f'frame,b{t},BlockStrip.word' if t<6 else f'frame,stage,a{t-2},Strip.word'
 body+=f'  · refine ⟨{i},?_,?_,?_,?_,?_⟩ <;> simp [{simp}] <;> omega\n'
lo=old.index('theorem source_not_palindrome');hi=old.index('theorem first_palindrome_fifteen')
adapter=old[lo:hi].replace('theorem source_not_palindrome','private theorem source_not_palindrome').replace('family,a0,Strip.word','family,b0,BlockStrip.word')
body+='\n'+adapter
body+='''theorem ten_step_family_first_palindrome {n z : Nat}
    (hz : Represents z (family n)) :
    (∀ t : Nat, t<17 → ¬ Palindrome (orbit z t)) ∧ Palindrome (orbit z 17) := by
  constructor
  · intro t ht
    cases t with
    | zero => exact source_not_palindrome hz
    | succ k =>
      obtain ⟨i,hi,hbig,h1,hne0,hne11⟩ := row_obstruction n k (by omega)
      exact next_not_palindrome (all_rows hz k (by omega)) i hi hbig h1 hne0 hne11
  · exact low_represents_palindrome (all_rows hz 16 (by decide))
      (terminal_low (2*n)).1 (terminal_low (2*n)).2

theorem ten_step_family_widths (n : Nat) :
    width (family n)=21+4*n ∧ width (u18 (2*n))=24+4*n := by
  constructor
  · simp [family,b0,BlockStrip.word,width,fullCoefficients,copies_length] <;> omega
  · have h := (widths (2*n)).2
    omega

theorem unbounded_ten_ancestor_controls (B : Nat) :
    ∃ n z, 0<z ∧ Represents z (family n) ∧ B<width (family n) ∧
      Represents (orbit z 10) (u18 (2*n)) ∧
      (∀ t : Nat, t<17 → ¬ Palindrome (orbit z t)) ∧ Palindrome (orbit z 17) := by
  obtain ⟨z,hz,hr⟩ := step_source_realizable (frame_step B 0 (by decide))
  have hrep : Represents z (family B) := hr
  refine ⟨B,z,hz,hrep,?_,ten_step_family_reaches_u18 hrep,
    (ten_step_family_first_palindrome hrep).1,(ten_step_family_first_palindrome hrep).2⟩
  rw [(ten_step_family_widths B).1]
  omega

end P196.Direct196Nongrowth.U18TenAncestor599
'''
p.write_text(body)
public=['family_shape','all_rows','ten_step_family_reaches_u18','ten_step_family_first_palindrome','ten_step_family_widths','unbounded_ten_ancestor_controls']
audit='import U18TenAncestor\nopen P196.Direct196Nongrowth.U18TenAncestor599\nset_option pp.universes true\nset_option pp.explicit true\n'
for n in public:audit+=f'#check {n}\n#print {n}\n#print axioms {n}\n'
(r/'U18TenAncestorAudit.lean').write_text(audit)
print('source bytes',len(body.encode()),'audit bytes',len(audit.encode()))
