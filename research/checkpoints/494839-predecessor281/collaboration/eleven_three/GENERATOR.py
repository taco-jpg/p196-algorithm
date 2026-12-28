from pathlib import Path
R=Path('/workspace/scratch/494839441414')
old=R/'semantic_pending/phase17_eleven_three/source/P196/W20ScalarT240/Terminal17ElevenThreeActual.lean'
new=R/'semantic_pending/phase17_eleven_three/append_repair/source/P196/W20ScalarT240/Terminal17ElevenThreeActual.lean'
before='      _ = [12,15,9,3,13,z] := by rw [q20]\n'
after='      _ = [12,15,9,3,13,z] := by rw [q20]; rfl\n'
text=old.read_text();assert text.count(before)==1
successor=text.replace(before,after);assert successor.replace(after,before)==text
new.parent.mkdir(parents=True,exist_ok=True);new.write_text(successor)
print(new)
