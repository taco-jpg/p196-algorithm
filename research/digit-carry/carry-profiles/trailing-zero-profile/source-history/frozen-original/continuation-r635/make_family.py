from pathlib import Path
R=Path(__file__).resolve().parent
P=R/'src'
defs=[
'if i = 0 then 1 else if i = 1 then 5 else if i < 4 then 0 else if i < n+8 then 8 else if i = n+8 then 3 else 9',
'if i = 0 then 0 else if i = 1 then 5 else if i = 2 then 0 else if i = 3 then 4 else if i = 4 then 6 else if i < n+8 then 7 else if i = n+8 then 4 else if i = n+9 then 9 else if i = n+10 then 4 else 1',
'if i = 0 then 1 else if i = 1 then 6 else if i = 2 then 4 else if i = 3 then 3 else if i = 4 then 1 else if i < n+8 then 5 else if i = n+8 then 1 else if i = n+9 then 4 else if i = n+10 then 5 else if i = n+11 then 6 else 1',
'if i < 2 then 2 else if i = 2 then 0 else if i = 3 then 8 else if i = 4 then 2 else if i = 5 then 0 else if i < n+8 then 1 else if i = n+8 then 3 else if i = n+9 then 7 else if i = n+10 then 9 else if i = n+11 then 2 else 3',
'if i = 0 then 5 else if i = 1 then 4 else if i = 2 then 9 else if i = 3 then 5 else if i = 4 then 6 else if i = 5 then 1 else if i < n+7 then 2 else if i = n+7 then 1 else if i = n+8 then 5 else if i = n+9 then 5 else if i = n+10 then 0 else 5',
'if i < 3 then 0 else if i = 3 then 1 else if i = 4 then 2 else if i = 5 then 3 else if i < n+7 then 4 else if i = n+7 then 2 else if i = n+8 then 1 else if i = n+9 then 1 else if i < n+12 then 0 else 1',
'if i < 2 then 1 else if i = 2 then 0 else if i = 3 then 1 else if i = 4 then 3 else if i = 5 then 4 else if i = 6 then 6 else if i < n+7 then 8 else if i = n+7 then 6 else if i = n+8 then 4 else if i = n+9 then 3 else if i = n+10 then 1 else if i = n+11 then 0 else 1']
cuts=[
'if i = 0 then 0 else if i < 4 then 1 else if i = 4 then 0 else if i ≤ n+8 then 1 else if i ≤ n+10 then 0 else 1',
'if i < 4 then 0 else if i ≤ n+10 then 1 else 0',
'if i < 2 then 0 else if i < 4 then 1 else if i < 6 then 0 else if i ≤ n+8 then 1 else if i ≤ n+11 then 0 else if i = n+12 then 1 else 0',
'if i = 4 ∨ i = n+10 ∨ i = n+11 then 1 else 0',
'if (0 < i ∧ i ≤ 5) ∨ n+9 ≤ i then 1 else 0']
ns='namespace DecimalZeroProfile.ZeroFamily\nopen Lychrel196 DecimalDigits FoldedDecimal\n'
end='end DecimalZeroProfile.ZeroFamily\n'
all_defs='width,columnSum,reflected,digit,d0,d1,d2,d3,d4,d5,d6,cut'
s='import ZeroFour\n\n'+ns+'\ndef width (n phase : Nat) : Nat :=\n  if phase = 0 then n+12 else if phase < 5 then n+13 else n+14\n\n'
for j,d in enumerate(defs):s+=f'def d{j} (n i : Nat) : Nat :=\n  '+d+'\n\n'
s+='def digit (n phase i : Nat) : Nat :=\n  match phase with\n'+''.join(f'  | {j} => d{j} n i\n' for j in range(6))+'  | _ => d6 n i\n\n'
s+='def cut (n phase i : Nat) : Nat :=\n  match phase with\n'+''.join(f'  | {j} => {c}\n' for j,c in enumerate(cuts))+'  | _ => 0\n\ndef row (n phase : Nat) : Nat := value (digit n phase) (width n phase)\n\n'
for j in range(7):s+=f'theorem d{j}_bound (n i : Nat) : d{j} n i ≤ 9 := by\n  simp only [d{j},apply_ite (fun (x : Nat) => x ≤ 9)]\n  simp\n\n'
s+='theorem digit_bound (n phase i : Nat) : digit n phase i ≤ 9 := by\n  rcases phase with _ | (_ | (_ | (_ | (_ | (_ | phase)))))\n'+''.join(f'  · exact d{j}_bound n i\n' for j in range(7))+'\n'
s+='theorem canonical (n phase : Nat) (hp : phase ≤ 6) :\n    Canonical (row n phase) (digit n phase) (width n phase) := by\n  have hw : 0 < width n phase := by\n    by_cases h : phase=0\n    · simp [width,h]\n    · by_cases h\' : phase<5 <;> simp [width,h,h\']\n  refine ⟨hw,fun i _ => digit_bound n phase i,?_,rfl⟩\n  rcases (by omega : '+' ∨ '.join('phase='+str(j) for j in range(7))+') with\n    '+'|'.join('rfl' for _ in range(7))+'\n'
for j in range(7):
 b=12 if j==0 else (13 if j<5 else 14)
 s+=f'  · have he : width n {j}-1 = n+{b-1} := by simp [width]\n    rw [he]\n    simp [digit,d0,d1,d2,d3,d4,d5,d6]\n    all_goals (split <;> omega)\n'
(P/'ZeroFamilyBase.lean').write_text(s+'\n'+end)

def partition(b,exp):
 return ('  simp [width] at hi\n  by_cases hl : i < 7\n  · rcases (by omega : '+ ' ∨ '.join('i='+str(j) for j in range(7))+') with\n      '+'|'.join('rfl' for _ in range(7))+'\n    all_goals simp only ['+exp+']\n    all_goals simp_all +arith <;> (repeat\' first | omega | (split <;> try omega))\n  · by_cases hm : i < n+'+str(b-7)+'\n    · simp only ['+exp+']\n      simp_all +arith <;> (repeat\' first | omega | (split <;> try omega))\n    · rcases (by omega : '+' ∨ '.join('i=n+'+str(j) for j in range(b-7,b))+') with\n        '+'|'.join('h' for _ in range(7))+'\n      all_goals rw [h]\n      all_goals simp only ['+exp+']\n      all_goals simp_all +arith <;> (repeat\' first | omega | (split <;> try omega))\n')
for j in range(6):
 b=12 if j==0 else (13 if j<5 else 14)
 s='import ZeroFamilyBase\n'+ns+'set_option maxHeartbeats 4000000 in\n'+f'theorem cut_rule_{j} (n i : Nat) (hi : i < width n {j}) :\n    cut n {j} (i+1) = (columnSum (digit n {j}) (width n {j}) i + cut n {j} i)/10 := by\n'+partition(b,all_defs)+end
 (P/f'ZeroFamilyCut{j}.lean').write_text(s)
s=''.join(f'import ZeroFamilyCut{j}\n' for j in range(6))+'\n'+ns+'\ntheorem cut_rule (n phase i : Nat) (hp : phase < 6) (hi : i < width n phase) :\n    cut n phase (i+1) = (columnSum (digit n phase) (width n phase) i + cut n phase i)/10 := by\n  rcases (by omega : '+' ∨ '.join('phase='+str(j) for j in range(6))+') with\n    '+'|'.join('rfl' for _ in range(6))+'\n'+''.join(f'  · exact cut_rule_{j} n i hi\n' for j in range(6))+'\ntheorem carries (n phase i : Nat) (hp : phase < 6) (hi : i ≤ width n phase) :\n    carry (columnSum (digit n phase) (width n phase)) i = cut n phase i := by\n  induction i with\n  | zero =>\n    simp only [carry]\n    rcases (by omega : '+' ∨ '.join('phase='+str(j) for j in range(6))+') with\n      '+'|'.join('rfl' for _ in range(6))+'\n    all_goals simp [cut]\n  | succ i ih =>\n    rw [carry,ih (by omega)]\n    exact (cut_rule n phase i hp (by omega)).symm\n\n'+end
(P/'ZeroFamily.lean').write_text(s)
for j in range(6):
 b=12 if j==0 else (13 if j<5 else 14)
 s='import ZeroFamily\n'+ns+'set_option maxHeartbeats 4000000 in\n'+f'theorem emission_{j} (n i : Nat) (hi : i < width n {j}) :\n    output (columnSum (digit n {j}) (width n {j})) i = digit n {j+1} i := by\n  unfold output\n  rw [carries n {j} i (by decide) (by omega)]\n'+partition(b,all_defs)+end
 (P/f'ZeroFamilyEmit{j}.lean').write_text(s)
