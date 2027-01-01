import BlockCutMacro

/-! SOURCE ONLY: not Lean-kernel replayed in this session.
Exact original folded FGF birth with a different odd guard; two independent
repeat counts; the two base rows cover the two terminal parity choices.
Paper proof and direct integer replay in alternating-terminal-guard.md.
No recursive renewal is claimed. -/
namespace Fusion196.AlternatingTerminalGuard
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.BlockCutMacro
open Fusion196.MultiwallRecharge (Phase)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def cuts : List (Nat × Nat) := [(5,2),(11,2)]
def param (u v i : Nat) : Nat := if i=5 then u else v

def odd0 : Phase := ⟨"57A6727271818181",some 8,"00:D0000000000000",0⟩
def odd1 : Phase := ⟨":?>=>4>4>2@2@2@2",some 16,";OTSRH?H?H=J=J=J=",1⟩
def odd2 : Phase := ⟨"17;99999979999999",none,"00:DDDDDDD00000000",0⟩
def odd3 : Phase := ⟨"2?2999999?BBBBBBB",none,"0:D:::::::NNNNNNNN",0⟩
def even0 : Phase := ⟨"57A6727271818185B",some 0,"00:D000000000000:D",0⟩
def even1 : Phase := ⟨":?>=>4>4>2@2@2@;@",some 2,";OTSRH?H?H=J=J=UPJ",1⟩
def even2 : Phase := ⟨"17;999999799999999",none,"00:DDDDDDD000000000",0⟩
def even3 : Phase := ⟨"2?2999999?BBBBBBBB",none,"0:D:::::::NNNNNNNNN",0⟩

theorem oddValid0 : Valid odd0 odd1 cuts := by decide +kernel
theorem oddValid1 : Valid odd1 odd2 cuts := by decide +kernel
theorem oddValid2 : Valid odd2 odd3 cuts := by decide +kernel
theorem evenValid0 : Valid even0 even1 cuts := by decide +kernel
theorem evenValid1 : Valid even1 even2 cuts := by decide +kernel
theorem evenValid2 : Valid even2 even3 cuts := by decide +kernel

theorem oddClock0 (u v : Nat) : CompleteStep (word odd0 (param u v) cuts) (word odd1 (param u v) cuts) := step_of_valid _ _ _ _ oddValid0
theorem oddClock1 (u v : Nat) : CompleteStep (word odd1 (param u v) cuts) (word odd2 (param u v) cuts) := step_of_valid _ _ _ _ oddValid1
theorem oddClock2 (u v : Nat) : CompleteStep (word odd2 (param u v) cuts) (word odd3 (param u v) cuts) := step_of_valid _ _ _ _ oddValid2
theorem evenClock0 (u v : Nat) : CompleteStep (word even0 (param u v) cuts) (word even1 (param u v) cuts) := step_of_valid _ _ _ _ evenValid0
theorem evenClock1 (u v : Nat) : CompleteStep (word even1 (param u v) cuts) (word even2 (param u v) cuts) := step_of_valid _ _ _ _ evenValid1
theorem evenClock2 (u v : Nat) : CompleteStep (word even2 (param u v) cuts) (word even3 (param u v) cuts) := step_of_valid _ _ _ _ evenValid2

#print axioms oddClock0
#print axioms oddClock1
#print axioms oddClock2
#print axioms evenClock0
#print axioms evenClock1
#print axioms evenClock2
end Fusion196.AlternatingTerminalGuard
