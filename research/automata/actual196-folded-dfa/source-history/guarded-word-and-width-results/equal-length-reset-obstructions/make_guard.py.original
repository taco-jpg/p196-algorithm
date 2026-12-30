from make_ranges import layers
from strip import render
from pathlib import Path

vals,guards=layers()
s="""import ImagePadding
import ImageFork
namespace Fusion196.Image
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 50000

"""
for m,ws in guards:
    s+=f'def deny{m} : List (List Nat) := {render(ws)}\n\n'
for m,ws in reversed(guards):
    prev='[]' if m in (3,9) else f'deny{m-1}'
    for i,xs in enumerate(ws):
        if m==3:continue
        s+=f'private theorem parent{m}_{i} : (parents {render(xs)}).all (fun x => decide (x ∈ ({prev} : List (List Nat)))) = true := by\n'
        if m==11 and xs[-1]==15:
            s+='  change (parents (target 15)).all _ = true\n  rw [two_layer_fork.2.1]\n  decide +kernel\n'
        elif m==10 and xs[-1]==17:
            s+='  rw [two_layer_fork.2.2.1]\n  decide +kernel\n'
        elif m==9 and xs[-1]==18:
            s+='  rw [two_layer_fork.2.2.2]\n  decide +kernel\n'
        else:
            s+='  decide +kernel\n'
    s+=f'\ntheorem cover{m} (w : List Nat) (h : w ∈ deny{m}) (x : List Nat) (hp : x ∈ parents w) :\n    x ∈ ({prev} : List (List Nat)) := by\n'
    if m==3:
        s+='  have ht : ∃ i ∈ List.range 9, w = [1,0,i] := by\n    simp only [deny3, List.mem_cons, List.not_mem_nil, or_false] at h\n    rcases h with '+'|'.join(['rfl']*9)+' <;> decide +kernel\n  obtain ⟨i,hi,rfl⟩ := ht\n  rw [low_third_absent i hi] at hp\n  exact hp\n'
    else:
        s+=f'  simp only [deny{m}, List.mem_cons, List.not_mem_nil, or_false] at h\n  rcases h with '+'|'.join(['rfl']*len(ws))+'\n'
        for i in range(len(ws)):
            s+=f'  · exact of_decide_eq_true (List.all_eq_true.mp parent{m}_{i} x hp)\n'
    s+=f'#print axioms cover{m}\n\n'
s+='end Fusion196.Image\n'
Path('GuardRows.lean').write_text(s)
