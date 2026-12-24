import P196.N228RootPrefix173Combined.WidthFive
import P196.N228RootPrefix173117.First228

namespace N228RootPrefix173Combined
set_option Elab.async false
set_option maxHeartbeats 8000000

def ninePairs : List (Nat × Nat) :=
  widthFivePairs.filter (fun p => decide (p≠(1,17)))

theorem nine_count : ninePairs.length=9 := by decide +kernel

/--The twelve-edge obstruction removes the final first-third/seventeen-fourth pair.-/
theorem first228_pair173_nine (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (c d : Nat) (T : List Nat)
    (hroot : Q (76*k.val) = [17,3,c,d]++T)
    (hwidth : 5≤(Q (76*k.val)).length) : (c,d)∈ninePairs := by
  have hp := first228_pair173_ten Q h k c d T hroot hwidth
  have hn : (c,d)≠(1,17) := by
    intro he
    have hc : c=1 := congrArg Prod.fst he
    have hd : d=17 := congrArg Prod.snd he
    subst c
    subst d
    exact N228RootPrefix173117.first228_no_prefix173117_width_five
      Q h k T hwidth hroot
  exact List.mem_filter.mpr ⟨hp,by simpa using hn⟩

#print axioms first228_pair173_nine
end N228RootPrefix173Combined
