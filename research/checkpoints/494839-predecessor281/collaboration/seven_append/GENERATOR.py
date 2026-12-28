from pathlib import Path
R=Path('/workspace/scratch/494839441414')
old=R/'semantic_pending/phase21_seven_eight/source/P196/W20ScalarT240/Terminal21SevenEightActual.lean'
new=R/'semantic_pending/phase21_seven_eight/append_repair/source/P196/W20ScalarT240/Terminal21SevenEightActual.lean'
before='      _ = [9,5,13,7,8] := by rw [q21four,value21]\n'
after='      _ = [9,5,13,7,8] := by rw [q21four,value21]; rfl\n'
source=old.read_text()
assert source.count(before)==1
successor=source.replace(before,after)
assert successor.replace(after,before)==source
new.parent.mkdir(parents=True,exist_ok=True)
new.write_text(successor)
print(new)
