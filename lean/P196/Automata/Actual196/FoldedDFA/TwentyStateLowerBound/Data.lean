import P196.Automata.Actual196.FoldedDFA.FinitePrefixCertificate.Certificate

/-! Literal twenty-prefix certificate data.
Input certificate SHA256: 50ca9bb6c4347103e1f828e462e317ffe68f5ee31b364abcd72f6d407a2ac4fb
Original eleven-prefix recovery is provenance; this extension has no optimality claim.
Center digits are doubled exactly once.
Negative folded traces stop at the predecessor of the recorded palindrome. -/
namespace Agent104.DFASafety.TwentyStateLowerBound
open Agent107.FoldedTransducer FinitePrefixCertificate
set_option Elab.async false

def recoveredPrefixes : List (List Nat) :=
  [[2, 15, 3], [2, 15], [1, 7, 11], [1, 7], [10, 6], [10], [18], [], [9, 3], [9], [18, 7], [4], [6], [7], [15], [1], [10, 6, 14], [9, 16], [5], [2, 15, 3, 2]]

def «prefix» (i : Fin 20) : List Nat := recoveredPrefixes.getD i.val []

def positiveSeed : Word := ⟨[7], some 18⟩
def positiveTail : List Word :=
  [⟨[15], some 16⟩, ⟨[6, 13], none⟩, ⟨[13, 7], none⟩, ⟨[4, 11], some 14⟩, ⟨[9, 3], some 10⟩, ⟨[18, 7], some 0⟩, ⟨[9, 16, 7], none⟩, ⟨[10, 6, 14], some 14⟩, ⟨[1, 7, 11, 10], none⟩, ⟨[2, 15, 3, 2], none⟩]

def recoveredNegativeWitnesses : List NegativeWitness := [
  -- Negative witness 0; recorded positive palindrome-hit time 3.
  ⟨⟨[2, 15, 2], none⟩, [⟨[5, 10, 5], none⟩, ⟨[11, 0, 11], none⟩]⟩,
  -- Negative witness 1; recorded positive palindrome-hit time 5.
  ⟨⟨[1, 7, 11, 2], none⟩, [⟨[2, 15, 2, 5], none⟩, ⟨[5, 10, 5, 10], none⟩, ⟨[11, 0, 12, 1], none⟩, ⟨[2, 2, 3, 4], some 2⟩]⟩,
  -- Negative witness 2; recorded positive palindrome-hit time 1.
  ⟨⟨[1, 7, 2], none⟩, []⟩,
  -- Negative witness 3; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6, 2], none⟩, [⟨[1, 7, 8], some 4⟩]⟩,
  -- Negative witness 4; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 2], none⟩, [⟨[1, 3], some 4⟩]⟩,
  -- Negative witness 5; recorded positive palindrome-hit time 7.
  ⟨⟨[18, 2], none⟩, [⟨[9, 11], some 4⟩, ⟨[10, 1, 6], none⟩, ⟨[1, 2, 7], some 12⟩, ⟨[2, 4, 15], some 4⟩, ⟨[4, 9, 10], some 10⟩, ⟨[9, 9, 1], some 2⟩]⟩,
  -- Negative witness 6; recorded positive palindrome-hit time 1.
  ⟨⟨[2], none⟩, []⟩,
  -- Negative witness 7; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 3, 2], none⟩, []⟩,
  -- Negative witness 8; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 2], none⟩, []⟩,
  -- Negative witness 9; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15, 3], some 0⟩, [⟨[5, 10, 7], some 0⟩, ⟨[11, 0, 15], some 0⟩, ⟨[2, 2, 6, 6], none⟩]⟩,
  -- Negative witness 10; recorded positive palindrome-hit time 1.
  ⟨⟨[4, 2], none⟩, []⟩,
  -- Negative witness 11; recorded positive palindrome-hit time 1.
  ⟨⟨[6, 2], none⟩, []⟩,
  -- Negative witness 12; recorded positive palindrome-hit time 1.
  ⟨⟨[7, 2], none⟩, []⟩,
  -- Negative witness 13; recorded positive palindrome-hit time 2.
  ⟨⟨[15, 2], none⟩, [⟨[6, 8], some 4⟩]⟩,
  -- Negative witness 14; recorded positive palindrome-hit time 1.
  ⟨⟨[1, 2], none⟩, []⟩,
  -- Negative witness 15; recorded positive palindrome-hit time 8.
  ⟨⟨[2, 15, 3], some 14⟩, [⟨[5, 10, 8], some 8⟩, ⟨[11, 0, 17], some 16⟩, ⟨[2, 2, 8, 15], none⟩, ⟨[4, 4, 17, 11], none⟩, ⟨[8, 9, 15, 4], none⟩, ⟨[17, 9, 10, 9], none⟩, ⟨[8, 8, 1, 1], some 0⟩]⟩,
  -- Negative witness 16; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15, 3, 7], none⟩, [⟨[5, 10, 7, 14], none⟩, ⟨[11, 0, 16, 9], none⟩, ⟨[2, 2, 7, 7], some 0⟩]⟩,
  -- Negative witness 17; recorded positive palindrome-hit time 1.
  ⟨⟨[5, 2], none⟩, []⟩,
  -- Negative witness 18; recorded positive palindrome-hit time 15.
  ⟨⟨[2, 15, 3], none⟩, [⟨[5, 10, 7], none⟩, ⟨[11, 0, 15], none⟩, ⟨[2, 2, 6], some 12⟩, ⟨[4, 4, 13], some 4⟩, ⟨[8, 9, 6], some 10⟩, ⟨[16, 18, 13], some 0⟩, ⟨[7, 16, 13, 4], none⟩, ⟨[15, 13, 7, 9], none⟩, ⟨[6, 10, 11, 16], some 18⟩, ⟨[13, 1, 4, 14], some 18⟩, ⟨[4, 5, 5, 9, 14], none⟩, ⟨[8, 10, 11, 9, 9], none⟩, ⟨[17, 1, 4, 0, 0], none⟩, ⟨[8, 9, 5, 4, 0], some 0⟩]⟩,
  -- Negative witness 19; recorded positive palindrome-hit time 11.
  ⟨⟨[1, 7, 11, 3, 2], none⟩, [⟨[2, 15, 2, 7, 4], none⟩, ⟨[5, 10, 5, 14, 8], none⟩, ⟨[11, 0, 12, 8, 17], none⟩, ⟨[2, 2, 3, 11, 16], some 16⟩, ⟨[4, 4, 7, 3, 14], some 14⟩, ⟨[8, 8, 14, 7, 9], some 10⟩, ⟨[16, 17, 8, 16, 9], some 0⟩, ⟨[7, 15, 16, 15, 6, 10], none⟩, ⟨[15, 11, 14, 11, 14, 1], none⟩, ⟨[6, 8, 7, 7, 7, 6], some 2⟩]⟩,
  -- Negative witness 20; recorded positive palindrome-hit time 1.
  ⟨⟨[1, 7, 3, 2], none⟩, []⟩,
  -- Negative witness 21; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6, 3, 2], none⟩, [⟨[1, 7, 9, 5], some 4⟩]⟩,
  -- Negative witness 22; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 3, 2], none⟩, [⟨[1, 4, 5], some 4⟩]⟩,
  -- Negative witness 23; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15, 7], some 0⟩, [⟨[5, 10, 15], some 0⟩, ⟨[11, 1, 11], some 2⟩, ⟨[2, 3, 3, 4], none⟩]⟩,
  -- Negative witness 24; recorded positive palindrome-hit time 1.
  ⟨⟨[3, 2], none⟩, []⟩,
  -- Negative witness 25; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 3, 3, 2], none⟩, []⟩,
  -- Negative witness 26; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15], some 0⟩, [⟨[5, 10], some 2⟩, ⟨[11, 0], some 6⟩, ⟨[2, 2, 6], none⟩]⟩,
  -- Negative witness 27; recorded positive palindrome-hit time 1.
  ⟨⟨[4, 3, 2], none⟩, []⟩,
  -- Negative witness 28; recorded positive palindrome-hit time 1.
  ⟨⟨[6, 3, 2], none⟩, []⟩,
  -- Negative witness 29; recorded positive palindrome-hit time 1.
  ⟨⟨[7, 3, 2], none⟩, []⟩,
  -- Negative witness 30; recorded positive palindrome-hit time 2.
  ⟨⟨[15, 3, 2], none⟩, [⟨[6, 9, 5], some 4⟩]⟩,
  -- Negative witness 31; recorded positive palindrome-hit time 1.
  ⟨⟨[1, 3, 2], none⟩, []⟩,
  -- Negative witness 32; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15], some 14⟩, [⟨[5, 11], some 10⟩, ⟨[11, 3], some 2⟩, ⟨[2, 5, 5], none⟩]⟩,
  -- Negative witness 33; recorded positive palindrome-hit time 3.
  ⟨⟨[9, 16, 3, 2], none⟩, [⟨[10, 6, 10, 5], some 4⟩, ⟨[1, 7, 7, 6, 9], none⟩]⟩,
  -- Negative witness 34; recorded positive palindrome-hit time 1.
  ⟨⟨[5, 3, 2], none⟩, []⟩,
  -- Negative witness 35; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15], none⟩, [⟨[5, 11], none⟩, ⟨[11, 3], none⟩, ⟨[2, 5], some 6⟩]⟩,
  -- Negative witness 36; recorded positive palindrome-hit time 15.
  ⟨⟨[1, 7, 10], none⟩, [⟨[2, 15, 1], none⟩, ⟨[5, 10, 3], none⟩, ⟨[11, 0, 7], none⟩, ⟨[2, 2, 7], some 14⟩, ⟨[4, 4, 15], some 8⟩, ⟨[8, 9, 10], some 18⟩, ⟨[17, 9, 1], some 18⟩, ⟨[8, 7, 11, 10], none⟩, ⟨[16, 15, 3, 2], none⟩, ⟨[7, 13, 9, 5], some 4⟩, ⟨[15, 6, 9, 11], some 8⟩, ⟨[6, 12, 16, 1, 10], none⟩, ⟨[13, 5, 13, 4, 1], none⟩, ⟨[4, 9, 9, 8, 5], some 2⟩]⟩,
  -- Negative witness 37; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6, 10], none⟩, [⟨[1, 7, 7], some 2⟩]⟩,
  -- Negative witness 38; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 10], none⟩, [⟨[1, 2], some 2⟩]⟩,
  -- Negative witness 39; recorded positive palindrome-hit time 4.
  ⟨⟨[18, 10], none⟩, [⟨[9, 10], some 2⟩, ⟨[10, 0, 3], none⟩, ⟨[1, 1, 3], some 6⟩]⟩,
  -- Negative witness 40; recorded positive palindrome-hit time 2.
  ⟨⟨[10], none⟩, [⟨[1], some 2⟩]⟩,
  -- Negative witness 41; recorded positive palindrome-hit time 7.
  ⟨⟨[1, 7, 11], some 10⟩, [⟨[2, 15, 3], some 2⟩, ⟨[5, 10, 7], some 4⟩, ⟨[11, 0, 15], some 8⟩, ⟨[2, 2, 6, 14], none⟩, ⟨[4, 4, 13, 9], none⟩, ⟨[8, 9, 7, 0], none⟩]⟩,
  -- Negative witness 42; recorded positive palindrome-hit time 3.
  ⟨⟨[9, 10], none⟩, [⟨[10, 0], some 2⟩, ⟨[1, 1, 2], none⟩]⟩,
  -- Negative witness 43; recorded positive palindrome-hit time 6.
  ⟨⟨[1, 7, 11], some 0⟩, [⟨[2, 15, 2], some 2⟩, ⟨[5, 10, 5], some 4⟩, ⟨[11, 0, 11], some 8⟩, ⟨[2, 2, 2, 10], none⟩, ⟨[4, 4, 5, 1], none⟩]⟩,
  -- Negative witness 44; recorded positive palindrome-hit time 2.
  ⟨⟨[4, 10], none⟩, [⟨[9, 1], none⟩]⟩,
  -- Negative witness 45; recorded positive palindrome-hit time 3.
  ⟨⟨[6, 10], none⟩, [⟨[13, 1], none⟩, ⟨[4, 5], some 2⟩]⟩,
  -- Negative witness 46; recorded positive palindrome-hit time 3.
  ⟨⟨[7, 10], none⟩, [⟨[15, 1], none⟩, ⟨[6, 7], some 2⟩]⟩,
  -- Negative witness 47; recorded positive palindrome-hit time 2.
  ⟨⟨[15, 10], none⟩, [⟨[6, 7], some 2⟩]⟩,
  -- Negative witness 48; recorded positive palindrome-hit time 2.
  ⟨⟨[1, 10], none⟩, [⟨[3, 1], none⟩]⟩,
  -- Negative witness 49; recorded positive palindrome-hit time 5.
  ⟨⟨[1, 7, 11], some 14⟩, [⟨[2, 15, 3], some 10⟩, ⟨[5, 10, 8], some 0⟩, ⟨[11, 0, 17], some 0⟩, ⟨[2, 2, 8, 8], none⟩]⟩,
  -- Negative witness 50; recorded positive palindrome-hit time 5.
  ⟨⟨[1, 7, 11, 7], none⟩, [⟨[2, 15, 2, 15], none⟩, ⟨[5, 10, 6, 11], none⟩, ⟨[11, 0, 14, 3], none⟩, ⟨[2, 2, 5, 8], some 6⟩]⟩,
  -- Negative witness 51; recorded positive palindrome-hit time 3.
  ⟨⟨[5, 10], none⟩, [⟨[11, 1], none⟩, ⟨[2, 3], some 2⟩]⟩,
  -- Negative witness 52; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15, 3, 2, 10], none⟩, [⟨[5, 10, 7, 5, 1], none⟩, ⟨[11, 0, 15, 10, 2], none⟩, ⟨[2, 2, 6, 7, 3], some 4⟩]⟩,
  -- Negative witness 53; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6, 11, 10], none⟩, [⟨[1, 7, 8, 3], some 2⟩]⟩,
  -- Negative witness 54; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 11, 10], none⟩, [⟨[1, 3, 3], some 2⟩]⟩,
  -- Negative witness 55; recorded positive palindrome-hit time 1.
  ⟨⟨[1, 7, 7], some 0⟩, []⟩,
  -- Negative witness 56; recorded positive palindrome-hit time 2.
  ⟨⟨[11, 10], none⟩, [⟨[2, 3], some 2⟩]⟩,
  -- Negative witness 57; recorded positive palindrome-hit time 5.
  ⟨⟨[1, 7], some 10⟩, [⟨[2, 15], some 0⟩, ⟨[5, 10], some 2⟩, ⟨[11, 0], some 6⟩, ⟨[2, 2, 6], none⟩]⟩,
  -- Negative witness 58; recorded positive palindrome-hit time 3.
  ⟨⟨[9, 11, 10], none⟩, [⟨[10, 1, 3], some 2⟩, ⟨[1, 2, 4, 5], none⟩]⟩,
  -- Negative witness 59; recorded positive palindrome-hit time 1.
  ⟨⟨[1, 7], some 0⟩, []⟩,
  -- Negative witness 60; recorded positive palindrome-hit time 2.
  ⟨⟨[4, 11, 10], none⟩, [⟨[9, 3, 2], none⟩]⟩,
  -- Negative witness 61; recorded positive palindrome-hit time 3.
  ⟨⟨[6, 11, 10], none⟩, [⟨[13, 3, 2], none⟩, ⟨[4, 7, 5], some 4⟩]⟩,
  -- Negative witness 62; recorded positive palindrome-hit time 3.
  ⟨⟨[7, 11, 10], none⟩, [⟨[15, 3, 2], none⟩, ⟨[6, 9, 5], some 4⟩]⟩,
  -- Negative witness 63; recorded positive palindrome-hit time 2.
  ⟨⟨[15, 11, 10], none⟩, [⟨[6, 8, 3], some 2⟩]⟩,
  -- Negative witness 64; recorded positive palindrome-hit time 2.
  ⟨⟨[1, 11, 10], none⟩, [⟨[3, 3, 2], none⟩]⟩,
  -- Negative witness 65; recorded positive palindrome-hit time 6.
  ⟨⟨[1, 7], some 14⟩, [⟨[2, 15], some 8⟩, ⟨[5, 10], some 18⟩, ⟨[11, 1], some 18⟩, ⟨[2, 3, 10], none⟩, ⟨[4, 7, 1], none⟩]⟩,
  -- Negative witness 66; recorded positive palindrome-hit time 1.
  ⟨⟨[1, 7, 7], none⟩, []⟩,
  -- Negative witness 67; recorded positive palindrome-hit time 3.
  ⟨⟨[5, 11, 10], none⟩, [⟨[11, 3, 2], none⟩, ⟨[2, 5, 5], some 4⟩]⟩,
  -- Negative witness 68; recorded positive palindrome-hit time 1.
  ⟨⟨[1, 7], none⟩, []⟩,
  -- Negative witness 69; recorded positive palindrome-hit time 4.
  ⟨⟨[10, 14], some 14⟩, [⟨[1, 6, 10], none⟩, ⟨[2, 13, 1], none⟩, ⟨[5, 6, 3], none⟩]⟩,
  -- Negative witness 70; recorded positive palindrome-hit time 6.
  ⟨⟨[10, 6, 7], some 0⟩, [⟨[1, 7, 13, 7], none⟩, ⟨[2, 15, 6, 15], none⟩, ⟨[5, 10, 14, 11], none⟩, ⟨[11, 1, 10, 4], none⟩, ⟨[2, 3, 2, 5], some 8⟩]⟩,
  -- Negative witness 71; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6, 1, 7, 11, 10], none⟩, [⟨[1, 7, 7, 8, 9, 3], some 2⟩]⟩,
  -- Negative witness 72; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6], some 10⟩, [⟨[1, 7, 7], none⟩]⟩,
  -- Negative witness 73; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6, 3], some 10⟩, [⟨[1, 7, 9, 4], none⟩]⟩,
  -- Negative witness 74; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6], some 0⟩, [⟨[1, 7, 6], none⟩]⟩,
  -- Negative witness 75; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 6, 11], some 14⟩, [⟨[1, 7, 8, 7], none⟩]⟩,
  -- Negative witness 76; recorded positive palindrome-hit time 3.
  ⟨⟨[6, 14], some 14⟩, [⟨[13, 9], some 10⟩, ⟨[4, 4, 1], none⟩]⟩,
  -- Negative witness 77; recorded positive palindrome-hit time 3.
  ⟨⟨[7, 14], some 14⟩, [⟨[15, 9], some 10⟩, ⟨[6, 6, 1], none⟩]⟩,
  -- Negative witness 78; recorded positive palindrome-hit time 4.
  ⟨⟨[15, 14], some 14⟩, [⟨[6, 11, 10], none⟩, ⟨[13, 3, 2], none⟩, ⟨[4, 7, 5], some 4⟩]⟩,
  -- Negative witness 79; recorded positive palindrome-hit time 3.
  ⟨⟨[1, 14], some 14⟩, [⟨[3, 9], some 10⟩, ⟨[7, 9], some 0⟩]⟩,
  -- Negative witness 80; recorded positive palindrome-hit time 17.
  ⟨⟨[10, 6], some 14⟩, [⟨[1, 7, 11], none⟩, ⟨[2, 15, 3], none⟩, ⟨[5, 10, 7], none⟩, ⟨[11, 0, 15], none⟩, ⟨[2, 2, 6], some 12⟩, ⟨[4, 4, 13], some 4⟩, ⟨[8, 9, 6], some 10⟩, ⟨[16, 18, 13], some 0⟩, ⟨[7, 16, 13, 4], none⟩, ⟨[15, 13, 7, 9], none⟩, ⟨[6, 10, 11, 16], some 18⟩, ⟨[13, 1, 4, 14], some 18⟩, ⟨[4, 5, 5, 9, 14], none⟩, ⟨[8, 10, 11, 9, 9], none⟩, ⟨[17, 1, 4, 0, 0], none⟩, ⟨[8, 9, 5, 4, 0], some 0⟩]⟩,
  -- Negative witness 81; recorded positive palindrome-hit time 3.
  ⟨⟨[9, 16, 14], some 14⟩, [⟨[10, 6, 12, 10], none⟩, ⟨[1, 7, 9, 4], some 2⟩]⟩,
  -- Negative witness 82; recorded positive palindrome-hit time 3.
  ⟨⟨[5, 14], some 14⟩, [⟨[11, 9], some 10⟩, ⟨[2, 2, 1], none⟩]⟩,
  -- Negative witness 83; recorded positive palindrome-hit time 6.
  ⟨⟨[10, 6], none⟩, [⟨[1, 7], some 12⟩, ⟨[2, 15], some 4⟩, ⟨[5, 10], some 10⟩, ⟨[11, 1], some 2⟩, ⟨[2, 3, 3], none⟩]⟩,
  -- Negative witness 84; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 7], some 0⟩, [⟨[1, 8, 7], none⟩]⟩,
  -- Negative witness 85; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 4, 11], some 14⟩, [⟨[1, 5, 6, 7], none⟩]⟩,
  -- Negative witness 86; recorded positive palindrome-hit time 2.
  ⟨⟨[10], some 10⟩, [⟨[1, 2], none⟩]⟩,
  -- Negative witness 87; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 3], some 10⟩, [⟨[1, 4, 4], none⟩]⟩,
  -- Negative witness 88; recorded positive palindrome-hit time 2.
  ⟨⟨[10], some 0⟩, [⟨[1, 1], none⟩]⟩,
  -- Negative witness 89; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 11], some 14⟩, [⟨[1, 3, 7], none⟩]⟩,
  -- Negative witness 90; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 13], none⟩, [⟨[1, 5], some 8⟩]⟩,
  -- Negative witness 91; recorded positive palindrome-hit time 3.
  ⟨⟨[10], some 18⟩, [⟨[1, 10], none⟩, ⟨[3, 1], none⟩]⟩,
  -- Negative witness 92; recorded positive palindrome-hit time 2.
  ⟨⟨[10], some 16⟩, [⟨[1, 8], none⟩]⟩,
  -- Negative witness 93; recorded positive palindrome-hit time 2.
  ⟨⟨[10, 7, 11, 10], none⟩, [⟨[1, 8, 9, 3], some 2⟩]⟩,
  -- Negative witness 94; recorded positive palindrome-hit time 2.
  ⟨⟨[10], some 14⟩, [⟨[1, 6], none⟩]⟩,
  -- Negative witness 95; recorded positive palindrome-hit time 6.
  ⟨⟨[10, 7], none⟩, [⟨[1, 8], some 14⟩, ⟨[2, 17], some 8⟩, ⟨[5, 14], some 18⟩, ⟨[11, 9], some 18⟩, ⟨[2, 2, 9], none⟩]⟩,
  -- Negative witness 96; recorded positive palindrome-hit time 3.
  ⟨⟨[5, 6, 14], some 14⟩, [⟨[10, 13, 9], some 10⟩, ⟨[1, 5, 4, 1], none⟩]⟩,
  -- Negative witness 97; recorded positive palindrome-hit time 1.
  ⟨⟨[7], some 0⟩, []⟩,
  -- Negative witness 98; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 3, 7], some 0⟩, []⟩,
  -- Negative witness 99; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 7], some 0⟩, []⟩,
  -- Negative witness 100; recorded positive palindrome-hit time 2.
  ⟨⟨[18], some 0⟩, [⟨[9, 9], none⟩]⟩,
  -- Negative witness 101; recorded positive palindrome-hit time 1.
  ⟨⟨[4, 7], some 0⟩, []⟩,
  -- Negative witness 102; recorded positive palindrome-hit time 1.
  ⟨⟨[6, 7], some 0⟩, []⟩,
  -- Negative witness 103; recorded positive palindrome-hit time 1.
  ⟨⟨[7, 7], some 0⟩, []⟩,
  -- Negative witness 104; recorded positive palindrome-hit time 5.
  ⟨⟨[15, 7], some 0⟩, [⟨[6, 13, 7], none⟩, ⟨[13, 6, 15], none⟩, ⟨[4, 10, 12], some 12⟩, ⟨[9, 1, 6], some 6⟩]⟩,
  -- Negative witness 105; recorded positive palindrome-hit time 4.
  ⟨⟨[18], some 14⟩, [⟨[9, 14], none⟩, ⟨[10, 4], some 10⟩, ⟨[1, 5, 5], none⟩]⟩,
  -- Negative witness 106; recorded positive palindrome-hit time 4.
  ⟨⟨[18, 7], none⟩, [⟨[9, 16], some 14⟩, ⟨[10, 6, 12], none⟩, ⟨[1, 7, 9], some 6⟩]⟩,
  -- Negative witness 107; recorded positive palindrome-hit time 1.
  ⟨⟨[5, 7], some 0⟩, []⟩,
  -- Negative witness 108; recorded positive palindrome-hit time 6.
  ⟨⟨[18], none⟩, [⟨[9], some 18⟩, ⟨[10, 8], none⟩, ⟨[1, 9], some 16⟩, ⟨[3, 9], some 12⟩, ⟨[7, 9], some 4⟩]⟩,
  -- Negative witness 109; recorded positive palindrome-hit time 2.
  ⟨⟨[], some 10⟩, [⟨[1], none⟩]⟩,
  -- Negative witness 110; recorded positive palindrome-hit time 2.
  ⟨⟨[3], some 10⟩, [⟨[7], some 0⟩]⟩,
  -- Negative witness 111; recorded positive palindrome-hit time 4.
  ⟨⟨[18, 7, 7], some 18⟩, [⟨[9, 16, 14, 16], none⟩, ⟨[10, 6, 12, 12], some 14⟩, ⟨[1, 7, 9, 6, 8], none⟩]⟩,
  -- Negative witness 112; recorded positive palindrome-hit time 2.
  ⟨⟨[11], some 14⟩, [⟨[2, 7], none⟩]⟩,
  -- Negative witness 113; recorded positive palindrome-hit time 2.
  ⟨⟨[13], none⟩, [⟨[4], some 8⟩]⟩,
  -- Negative witness 114; recorded positive palindrome-hit time 2.
  ⟨⟨[], some 18⟩, [⟨[9], none⟩]⟩,
  -- Negative witness 115; recorded positive palindrome-hit time 2.
  ⟨⟨[], some 16⟩, [⟨[7], none⟩]⟩,
  -- Negative witness 116; recorded positive palindrome-hit time 3.
  ⟨⟨[1, 10, 6, 14], some 14⟩, [⟨[3, 0, 14, 9], some 10⟩, ⟨[6, 1, 9, 0], some 2⟩]⟩,
  -- Negative witness 117; recorded positive palindrome-hit time 2.
  ⟨⟨[], some 14⟩, [⟨[5], none⟩]⟩,
  -- Negative witness 118; recorded positive palindrome-hit time 1.
  ⟨⟨[7], none⟩, []⟩,
  -- Negative witness 119; recorded positive palindrome-hit time 3.
  ⟨⟨[5, 15], some 16⟩, [⟨[11, 11], some 14⟩, ⟨[2, 4, 7], none⟩]⟩,
  -- Negative witness 120; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15, 3, 2, 7], some 18⟩, [⟨[5, 10, 7, 4, 15], some 16⟩, ⟨[11, 0, 15, 9, 11], some 14⟩, ⟨[2, 2, 6, 6, 2, 7], none⟩]⟩,
  -- Negative witness 121; recorded positive palindrome-hit time 3.
  ⟨⟨[9], some 10⟩, [⟨[10, 0], none⟩, ⟨[1, 1], some 0⟩]⟩,
  -- Negative witness 122; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 3], some 0⟩, []⟩,
  -- Negative witness 123; recorded positive palindrome-hit time 2.
  ⟨⟨[4], some 10⟩, [⟨[9], some 0⟩]⟩,
  -- Negative witness 124; recorded positive palindrome-hit time 3.
  ⟨⟨[6], some 10⟩, [⟨[13], some 0⟩, ⟨[4, 4], none⟩]⟩,
  -- Negative witness 125; recorded positive palindrome-hit time 3.
  ⟨⟨[7], some 10⟩, [⟨[15], some 0⟩, ⟨[6, 6], none⟩]⟩,
  -- Negative witness 126; recorded positive palindrome-hit time 2.
  ⟨⟨[15], some 10⟩, [⟨[6, 7], none⟩]⟩,
  -- Negative witness 127; recorded positive palindrome-hit time 2.
  ⟨⟨[1], some 10⟩, [⟨[3], some 0⟩]⟩,
  -- Negative witness 128; recorded positive palindrome-hit time 7.
  ⟨⟨[10, 6, 14], some 10⟩, [⟨[1, 7, 11, 6], none⟩, ⟨[2, 15, 2, 13], none⟩, ⟨[5, 10, 6, 7], none⟩, ⟨[11, 0, 13, 14], none⟩, ⟨[2, 2, 4, 9], some 10⟩, ⟨[4, 4, 9, 9], some 0⟩]⟩,
  -- Negative witness 129; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 3, 7], none⟩, []⟩,
  -- Negative witness 130; recorded positive palindrome-hit time 2.
  ⟨⟨[5], some 10⟩, [⟨[11], some 0⟩]⟩,
  -- Negative witness 131; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 3], none⟩, []⟩,
  -- Negative witness 132; recorded positive palindrome-hit time 1.
  ⟨⟨[9], some 0⟩, []⟩,
  -- Negative witness 133; recorded positive palindrome-hit time 2.
  ⟨⟨[4, 3], some 10⟩, [⟨[8, 7], some 0⟩]⟩,
  -- Negative witness 134; recorded positive palindrome-hit time 4.
  ⟨⟨[9, 13], none⟩, [⟨[10, 3], some 8⟩, ⟨[1, 4, 11], none⟩, ⟨[2, 9, 3], none⟩]⟩,
  -- Negative witness 135; recorded positive palindrome-hit time 5.
  ⟨⟨[9], some 18⟩, [⟨[10, 8], none⟩, ⟨[1, 9], some 16⟩, ⟨[3, 9], some 12⟩, ⟨[7, 9], some 4⟩]⟩,
  -- Negative witness 136; recorded positive palindrome-hit time 2.
  ⟨⟨[15, 3], some 10⟩, [⟨[6, 9, 4], none⟩]⟩,
  -- Negative witness 137; recorded positive palindrome-hit time 2.
  ⟨⟨[1, 3], some 10⟩, [⟨[2, 7], some 0⟩]⟩,
  -- Negative witness 138; recorded positive palindrome-hit time 3.
  ⟨⟨[9], some 14⟩, [⟨[10, 4], none⟩, ⟨[1, 5], some 8⟩]⟩,
  -- Negative witness 139; recorded positive palindrome-hit time 1.
  ⟨⟨[9, 7], none⟩, []⟩,
  -- Negative witness 140; recorded positive palindrome-hit time 3.
  ⟨⟨[5, 3], some 10⟩, [⟨[10, 7], some 0⟩, ⟨[1, 8, 7], none⟩]⟩,
  -- Negative witness 141; recorded positive palindrome-hit time 1.
  ⟨⟨[9], none⟩, []⟩,
  -- Negative witness 142; recorded positive palindrome-hit time 1.
  ⟨⟨[4], some 0⟩, []⟩,
  -- Negative witness 143; recorded positive palindrome-hit time 1.
  ⟨⟨[6], some 0⟩, []⟩,
  -- Negative witness 144; recorded positive palindrome-hit time 2.
  ⟨⟨[15], some 0⟩, [⟨[6, 6], none⟩]⟩,
  -- Negative witness 145; recorded positive palindrome-hit time 1.
  ⟨⟨[1], some 0⟩, []⟩,
  -- Negative witness 146; recorded positive palindrome-hit time 4.
  ⟨⟨[18, 7], some 14⟩, [⟨[9, 16, 12], none⟩, ⟨[10, 6, 10], some 6⟩, ⟨[1, 7, 7, 7], none⟩]⟩,
  -- Negative witness 147; recorded positive palindrome-hit time 4.
  ⟨⟨[18, 7, 7], none⟩, [⟨[9, 16, 14], some 14⟩, ⟨[10, 6, 12, 10], none⟩, ⟨[1, 7, 9, 4], some 2⟩]⟩,
  -- Negative witness 148; recorded positive palindrome-hit time 1.
  ⟨⟨[5], some 0⟩, []⟩,
  -- Negative witness 149; recorded positive palindrome-hit time 2.
  ⟨⟨[4, 13], none⟩, [⟨[9, 7], none⟩]⟩,
  -- Negative witness 150; recorded positive palindrome-hit time 3.
  ⟨⟨[7, 11], some 14⟩, [⟨[15, 3], some 10⟩, ⟨[6, 9, 4], none⟩]⟩,
  -- Negative witness 151; recorded positive palindrome-hit time 2.
  ⟨⟨[15, 11], some 14⟩, [⟨[6, 8, 7], none⟩]⟩,
  -- Negative witness 152; recorded positive palindrome-hit time 3.
  ⟨⟨[1, 11], some 14⟩, [⟨[3, 3], some 10⟩, ⟨[6, 7], some 0⟩]⟩,
  -- Negative witness 153; recorded positive palindrome-hit time 2.
  ⟨⟨[4], some 14⟩, [⟨[9], some 8⟩]⟩,
  -- Negative witness 154; recorded positive palindrome-hit time 1.
  ⟨⟨[4, 7], none⟩, []⟩,
  -- Negative witness 155; recorded positive palindrome-hit time 3.
  ⟨⟨[5, 11], some 14⟩, [⟨[11, 3], some 10⟩, ⟨[2, 5, 4], none⟩]⟩,
  -- Negative witness 156; recorded positive palindrome-hit time 1.
  ⟨⟨[4], none⟩, []⟩,
  -- Negative witness 157; recorded positive palindrome-hit time 4.
  ⟨⟨[6], some 18⟩, [⟨[13], some 16⟩, ⟨[4, 11], none⟩, ⟨[9, 3], none⟩]⟩,
  -- Negative witness 158; recorded positive palindrome-hit time 3.
  ⟨⟨[6], some 16⟩, [⟨[13], some 12⟩, ⟨[4, 7], none⟩]⟩,
  -- Negative witness 159; recorded positive palindrome-hit time 2.
  ⟨⟨[1, 13], none⟩, [⟨[3, 7], none⟩]⟩,
  -- Negative witness 160; recorded positive palindrome-hit time 4.
  ⟨⟨[6], some 14⟩, [⟨[13], some 8⟩, ⟨[4, 12], none⟩, ⟨[9, 5], none⟩]⟩,
  -- Negative witness 161; recorded positive palindrome-hit time 1.
  ⟨⟨[6, 7], none⟩, []⟩,
  -- Negative witness 162; recorded positive palindrome-hit time 4.
  ⟨⟨[5, 13], none⟩, [⟨[11, 7], none⟩, ⟨[2, 9], some 14⟩, ⟨[5, 9], some 8⟩]⟩,
  -- Negative witness 163; recorded positive palindrome-hit time 1.
  ⟨⟨[6], none⟩, []⟩,
  -- Negative witness 164; recorded positive palindrome-hit time 3.
  ⟨⟨[7], some 16⟩, [⟨[15], some 12⟩, ⟨[6, 9], none⟩]⟩,
  -- Negative witness 165; recorded positive palindrome-hit time 6.
  ⟨⟨[7, 7, 11, 10], none⟩, [⟨[14, 15, 3, 2], none⟩, ⟨[5, 11, 9, 5], some 4⟩, ⟨[11, 2, 9, 11], some 8⟩, ⟨[2, 4, 12, 1, 10], none⟩, ⟨[4, 9, 4, 4, 1], none⟩]⟩,
  -- Negative witness 166; recorded positive palindrome-hit time 5.
  ⟨⟨[7], some 14⟩, [⟨[15], some 8⟩, ⟨[6, 14], none⟩, ⟨[13, 9], none⟩, ⟨[4, 4], some 0⟩]⟩,
  -- Negative witness 167; recorded positive palindrome-hit time 1.
  ⟨⟨[7, 7], none⟩, []⟩,
  -- Negative witness 168; recorded positive palindrome-hit time 3.
  ⟨⟨[5], some 18⟩, [⟨[11], some 16⟩, ⟨[2, 9], none⟩]⟩,
  -- Negative witness 169; recorded positive palindrome-hit time 3.
  ⟨⟨[1], some 16⟩, [⟨[3], some 12⟩, ⟨[7], some 4⟩]⟩,
  -- Negative witness 170; recorded positive palindrome-hit time 4.
  ⟨⟨[15], some 14⟩, [⟨[6, 11], none⟩, ⟨[13, 3], none⟩, ⟨[4, 7], some 6⟩]⟩,
  -- Negative witness 171; recorded positive palindrome-hit time 9.
  ⟨⟨[9, 16], some 16⟩, [⟨[10, 6, 14], none⟩, ⟨[1, 7, 11], some 10⟩, ⟨[2, 15, 3], some 2⟩, ⟨[5, 10, 7], some 4⟩, ⟨[11, 0, 15], some 8⟩, ⟨[2, 2, 6, 14], none⟩, ⟨[4, 4, 13, 9], none⟩, ⟨[8, 9, 7, 0], none⟩]⟩,
  -- Negative witness 172; recorded positive palindrome-hit time 3.
  ⟨⟨[5], some 16⟩, [⟨[11], some 12⟩, ⟨[2, 5], none⟩]⟩,
  -- Negative witness 173; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15, 3, 2], some 16⟩, [⟨[5, 10, 7, 5], some 12⟩, ⟨[11, 0, 15, 11], some 4⟩, ⟨[2, 2, 6, 8, 6], none⟩]⟩,
  -- Negative witness 174; recorded positive palindrome-hit time 2.
  ⟨⟨[1], some 14⟩, [⟨[3], some 8⟩]⟩,
  -- Negative witness 175; recorded positive palindrome-hit time 3.
  ⟨⟨[5, 7, 11, 10], none⟩, [⟨[10, 15, 3, 2], none⟩, ⟨[1, 7, 9, 5], some 4⟩]⟩,
  -- Negative witness 176; recorded positive palindrome-hit time 1.
  ⟨⟨[1], none⟩, []⟩,
  -- Negative witness 177; recorded positive palindrome-hit time 3.
  ⟨⟨[9, 16], some 14⟩, [⟨[10, 6, 12], none⟩, ⟨[1, 7, 9], some 6⟩]⟩,
  -- Negative witness 178; recorded positive palindrome-hit time 4.
  ⟨⟨[5], some 14⟩, [⟨[11], some 8⟩, ⟨[2, 10], none⟩, ⟨[5, 1], none⟩]⟩,
  -- Negative witness 179; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15, 3, 2], some 14⟩, [⟨[5, 10, 7, 5], some 8⟩, ⟨[11, 0, 15, 10], some 16⟩, ⟨[2, 2, 6, 7, 8], none⟩]⟩,
  -- Negative witness 180; recorded positive palindrome-hit time 1.
  ⟨⟨[5, 7], none⟩, []⟩,
  -- Negative witness 181; recorded positive palindrome-hit time 4.
  ⟨⟨[2, 15, 3, 2, 7], none⟩, [⟨[5, 10, 7, 4, 14], none⟩, ⟨[11, 0, 15, 9, 9], none⟩, ⟨[2, 2, 6, 6, 0], some 0⟩]⟩,
  -- Negative witness 182; recorded positive palindrome-hit time 1.
  ⟨⟨[5], none⟩, []⟩
]

def negativeWitness (i : Fin 183) : NegativeWitness :=
  recoveredNegativeWitnesses.getD i.val ⟨⟨[], none⟩, []⟩

def recoveredComparisons : List (Comparison 20 183) := [
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩, [2], none, ⟨0, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, [2], none, ⟨1, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨3, by decide⟩, [2], none, ⟨2, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨4, by decide⟩, [2], none, ⟨3, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨5, by decide⟩, [2], none, ⟨4, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨6, by decide⟩, [2], none, ⟨5, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨7, by decide⟩, [2], none, ⟨6, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨8, by decide⟩, [2], none, ⟨7, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨9, by decide⟩, [2], none, ⟨8, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨0, by decide⟩, [], some 0, ⟨9, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨11, by decide⟩, [2], none, ⟨10, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨12, by decide⟩, [2], none, ⟨11, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨13, by decide⟩, [2], none, ⟨12, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨14, by decide⟩, [2], none, ⟨13, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨15, by decide⟩, [2], none, ⟨14, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨0, by decide⟩, [], some 14, ⟨15, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨0, by decide⟩, [7], none, ⟨16, by decide⟩⟩,
  ⟨⟨0, by decide⟩, ⟨18, by decide⟩, [2], none, ⟨17, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨0, by decide⟩, [], none, ⟨18, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨2, by decide⟩, [3, 2], none, ⟨19, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨3, by decide⟩, [3, 2], none, ⟨20, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨4, by decide⟩, [3, 2], none, ⟨21, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨5, by decide⟩, [3, 2], none, ⟨22, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨1, by decide⟩, [7], some 0, ⟨23, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨7, by decide⟩, [3, 2], none, ⟨24, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨8, by decide⟩, [3, 2], none, ⟨25, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨9, by decide⟩, [3, 2], none, ⟨7, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨1, by decide⟩, [], some 0, ⟨26, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨11, by decide⟩, [3, 2], none, ⟨27, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨12, by decide⟩, [3, 2], none, ⟨28, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨13, by decide⟩, [3, 2], none, ⟨29, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨14, by decide⟩, [3, 2], none, ⟨30, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨15, by decide⟩, [3, 2], none, ⟨31, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨1, by decide⟩, [], some 14, ⟨32, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨17, by decide⟩, [3, 2], none, ⟨33, by decide⟩⟩,
  ⟨⟨1, by decide⟩, ⟨18, by decide⟩, [3, 2], none, ⟨34, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨1, by decide⟩, [], none, ⟨35, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨3, by decide⟩, [10], none, ⟨36, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨4, by decide⟩, [10], none, ⟨37, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨5, by decide⟩, [10], none, ⟨38, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨6, by decide⟩, [10], none, ⟨39, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨7, by decide⟩, [10], none, ⟨40, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨2, by decide⟩, [], some 10, ⟨41, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨9, by decide⟩, [10], none, ⟨42, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨2, by decide⟩, [], some 0, ⟨43, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨11, by decide⟩, [10], none, ⟨44, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨12, by decide⟩, [10], none, ⟨45, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨13, by decide⟩, [10], none, ⟨46, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨14, by decide⟩, [10], none, ⟨47, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨15, by decide⟩, [10], none, ⟨48, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨2, by decide⟩, [], some 14, ⟨49, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨2, by decide⟩, [7], none, ⟨50, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨18, by decide⟩, [10], none, ⟨51, by decide⟩⟩,
  ⟨⟨2, by decide⟩, ⟨19, by decide⟩, [10], none, ⟨52, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨4, by decide⟩, [11, 10], none, ⟨53, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨5, by decide⟩, [11, 10], none, ⟨54, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨3, by decide⟩, [7], some 0, ⟨55, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨7, by decide⟩, [11, 10], none, ⟨56, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨3, by decide⟩, [], some 10, ⟨57, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨9, by decide⟩, [11, 10], none, ⟨58, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨3, by decide⟩, [], some 0, ⟨59, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨11, by decide⟩, [11, 10], none, ⟨60, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨12, by decide⟩, [11, 10], none, ⟨61, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨13, by decide⟩, [11, 10], none, ⟨62, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨14, by decide⟩, [11, 10], none, ⟨63, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨15, by decide⟩, [11, 10], none, ⟨64, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨3, by decide⟩, [], some 14, ⟨65, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨3, by decide⟩, [7], none, ⟨66, by decide⟩⟩,
  ⟨⟨3, by decide⟩, ⟨18, by decide⟩, [11, 10], none, ⟨67, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨3, by decide⟩, [], none, ⟨68, by decide⟩⟩,
  ⟨⟨4, by decide⟩, ⟨5, by decide⟩, [14], some 14, ⟨69, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨4, by decide⟩, [7], some 0, ⟨70, by decide⟩⟩,
  ⟨⟨7, by decide⟩, ⟨4, by decide⟩, [1, 7, 11, 10], none, ⟨71, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨4, by decide⟩, [], some 10, ⟨72, by decide⟩⟩,
  ⟨⟨9, by decide⟩, ⟨4, by decide⟩, [3], some 10, ⟨73, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨4, by decide⟩, [], some 0, ⟨74, by decide⟩⟩,
  ⟨⟨11, by decide⟩, ⟨4, by decide⟩, [11], some 14, ⟨75, by decide⟩⟩,
  ⟨⟨4, by decide⟩, ⟨12, by decide⟩, [14], some 14, ⟨76, by decide⟩⟩,
  ⟨⟨4, by decide⟩, ⟨13, by decide⟩, [14], some 14, ⟨77, by decide⟩⟩,
  ⟨⟨4, by decide⟩, ⟨14, by decide⟩, [14], some 14, ⟨78, by decide⟩⟩,
  ⟨⟨4, by decide⟩, ⟨15, by decide⟩, [14], some 14, ⟨79, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨4, by decide⟩, [], some 14, ⟨80, by decide⟩⟩,
  ⟨⟨4, by decide⟩, ⟨17, by decide⟩, [14], some 14, ⟨81, by decide⟩⟩,
  ⟨⟨4, by decide⟩, ⟨18, by decide⟩, [14], some 14, ⟨82, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨4, by decide⟩, [], none, ⟨83, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨5, by decide⟩, [7], some 0, ⟨84, by decide⟩⟩,
  ⟨⟨7, by decide⟩, ⟨5, by decide⟩, [4, 11], some 14, ⟨85, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨5, by decide⟩, [], some 10, ⟨86, by decide⟩⟩,
  ⟨⟨9, by decide⟩, ⟨5, by decide⟩, [3], some 10, ⟨87, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨5, by decide⟩, [], some 0, ⟨88, by decide⟩⟩,
  ⟨⟨11, by decide⟩, ⟨5, by decide⟩, [11], some 14, ⟨89, by decide⟩⟩,
  ⟨⟨12, by decide⟩, ⟨5, by decide⟩, [13], none, ⟨90, by decide⟩⟩,
  ⟨⟨13, by decide⟩, ⟨5, by decide⟩, [], some 18, ⟨91, by decide⟩⟩,
  ⟨⟨14, by decide⟩, ⟨5, by decide⟩, [], some 16, ⟨92, by decide⟩⟩,
  ⟨⟨15, by decide⟩, ⟨5, by decide⟩, [7, 11, 10], none, ⟨93, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨5, by decide⟩, [], some 14, ⟨94, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨5, by decide⟩, [7], none, ⟨95, by decide⟩⟩,
  ⟨⟨5, by decide⟩, ⟨18, by decide⟩, [6, 14], some 14, ⟨96, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨5, by decide⟩, [], none, ⟨40, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨7, by decide⟩, [7], some 0, ⟨97, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨8, by decide⟩, [7], some 0, ⟨98, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨9, by decide⟩, [7], some 0, ⟨99, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨6, by decide⟩, [], some 0, ⟨100, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨11, by decide⟩, [7], some 0, ⟨101, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨12, by decide⟩, [7], some 0, ⟨102, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨13, by decide⟩, [7], some 0, ⟨103, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨14, by decide⟩, [7], some 0, ⟨104, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨15, by decide⟩, [7], some 0, ⟨59, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨6, by decide⟩, [], some 14, ⟨105, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨6, by decide⟩, [7], none, ⟨106, by decide⟩⟩,
  ⟨⟨6, by decide⟩, ⟨18, by decide⟩, [7], some 0, ⟨107, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨6, by decide⟩, [], none, ⟨108, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨7, by decide⟩, [], some 10, ⟨109, by decide⟩⟩,
  ⟨⟨9, by decide⟩, ⟨7, by decide⟩, [3], some 10, ⟨110, by decide⟩⟩,
  ⟨⟨7, by decide⟩, ⟨10, by decide⟩, [7], some 18, ⟨111, by decide⟩⟩,
  ⟨⟨11, by decide⟩, ⟨7, by decide⟩, [11], some 14, ⟨112, by decide⟩⟩,
  ⟨⟨12, by decide⟩, ⟨7, by decide⟩, [13], none, ⟨113, by decide⟩⟩,
  ⟨⟨13, by decide⟩, ⟨7, by decide⟩, [], some 18, ⟨114, by decide⟩⟩,
  ⟨⟨14, by decide⟩, ⟨7, by decide⟩, [], some 16, ⟨115, by decide⟩⟩,
  ⟨⟨7, by decide⟩, ⟨15, by decide⟩, [10, 6, 14], some 14, ⟨116, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨7, by decide⟩, [], some 14, ⟨117, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨7, by decide⟩, [7], none, ⟨118, by decide⟩⟩,
  ⟨⟨7, by decide⟩, ⟨18, by decide⟩, [15], some 16, ⟨119, by decide⟩⟩,
  ⟨⟨7, by decide⟩, ⟨19, by decide⟩, [7], some 18, ⟨120, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨9, by decide⟩, [], some 10, ⟨121, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨8, by decide⟩, [], some 0, ⟨122, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨11, by decide⟩, [], some 10, ⟨123, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨12, by decide⟩, [], some 10, ⟨124, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨13, by decide⟩, [], some 10, ⟨125, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨14, by decide⟩, [], some 10, ⟨126, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨15, by decide⟩, [], some 10, ⟨127, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨16, by decide⟩, [], some 10, ⟨128, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨8, by decide⟩, [7], none, ⟨129, by decide⟩⟩,
  ⟨⟨8, by decide⟩, ⟨18, by decide⟩, [], some 10, ⟨130, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨8, by decide⟩, [], none, ⟨131, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨9, by decide⟩, [], some 0, ⟨132, by decide⟩⟩,
  ⟨⟨9, by decide⟩, ⟨11, by decide⟩, [3], some 10, ⟨133, by decide⟩⟩,
  ⟨⟨12, by decide⟩, ⟨9, by decide⟩, [13], none, ⟨134, by decide⟩⟩,
  ⟨⟨13, by decide⟩, ⟨9, by decide⟩, [], some 18, ⟨135, by decide⟩⟩,
  ⟨⟨9, by decide⟩, ⟨14, by decide⟩, [3], some 10, ⟨136, by decide⟩⟩,
  ⟨⟨9, by decide⟩, ⟨15, by decide⟩, [3], some 10, ⟨137, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨9, by decide⟩, [], some 14, ⟨138, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨9, by decide⟩, [7], none, ⟨139, by decide⟩⟩,
  ⟨⟨9, by decide⟩, ⟨18, by decide⟩, [3], some 10, ⟨140, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨9, by decide⟩, [], none, ⟨141, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨11, by decide⟩, [], some 0, ⟨142, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨12, by decide⟩, [], some 0, ⟨143, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨13, by decide⟩, [], some 0, ⟨97, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨14, by decide⟩, [], some 0, ⟨144, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨15, by decide⟩, [], some 0, ⟨145, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨10, by decide⟩, [], some 14, ⟨146, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨10, by decide⟩, [7], none, ⟨147, by decide⟩⟩,
  ⟨⟨10, by decide⟩, ⟨18, by decide⟩, [], some 0, ⟨148, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨10, by decide⟩, [], none, ⟨106, by decide⟩⟩,
  ⟨⟨12, by decide⟩, ⟨11, by decide⟩, [13], none, ⟨149, by decide⟩⟩,
  ⟨⟨11, by decide⟩, ⟨13, by decide⟩, [11], some 14, ⟨150, by decide⟩⟩,
  ⟨⟨11, by decide⟩, ⟨14, by decide⟩, [11], some 14, ⟨151, by decide⟩⟩,
  ⟨⟨11, by decide⟩, ⟨15, by decide⟩, [11], some 14, ⟨152, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨11, by decide⟩, [], some 14, ⟨153, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨11, by decide⟩, [7], none, ⟨154, by decide⟩⟩,
  ⟨⟨11, by decide⟩, ⟨18, by decide⟩, [11], some 14, ⟨155, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨11, by decide⟩, [], none, ⟨156, by decide⟩⟩,
  ⟨⟨13, by decide⟩, ⟨12, by decide⟩, [], some 18, ⟨157, by decide⟩⟩,
  ⟨⟨14, by decide⟩, ⟨12, by decide⟩, [], some 16, ⟨158, by decide⟩⟩,
  ⟨⟨12, by decide⟩, ⟨15, by decide⟩, [13], none, ⟨159, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨12, by decide⟩, [], some 14, ⟨160, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨12, by decide⟩, [7], none, ⟨161, by decide⟩⟩,
  ⟨⟨12, by decide⟩, ⟨18, by decide⟩, [13], none, ⟨162, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨12, by decide⟩, [], none, ⟨163, by decide⟩⟩,
  ⟨⟨14, by decide⟩, ⟨13, by decide⟩, [], some 16, ⟨164, by decide⟩⟩,
  ⟨⟨15, by decide⟩, ⟨13, by decide⟩, [7, 11, 10], none, ⟨165, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨13, by decide⟩, [], some 14, ⟨166, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨13, by decide⟩, [7], none, ⟨167, by decide⟩⟩,
  ⟨⟨13, by decide⟩, ⟨18, by decide⟩, [], some 18, ⟨168, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨13, by decide⟩, [], none, ⟨118, by decide⟩⟩,
  ⟨⟨14, by decide⟩, ⟨15, by decide⟩, [], some 16, ⟨169, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨14, by decide⟩, [], some 14, ⟨170, by decide⟩⟩,
  ⟨⟨14, by decide⟩, ⟨17, by decide⟩, [], some 16, ⟨171, by decide⟩⟩,
  ⟨⟨14, by decide⟩, ⟨18, by decide⟩, [], some 16, ⟨172, by decide⟩⟩,
  ⟨⟨14, by decide⟩, ⟨19, by decide⟩, [], some 16, ⟨173, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨15, by decide⟩, [], some 14, ⟨174, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨15, by decide⟩, [7], none, ⟨68, by decide⟩⟩,
  ⟨⟨15, by decide⟩, ⟨18, by decide⟩, [7, 11, 10], none, ⟨175, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨15, by decide⟩, [], none, ⟨176, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨17, by decide⟩, [], some 14, ⟨177, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨18, by decide⟩, [], some 14, ⟨178, by decide⟩⟩,
  ⟨⟨16, by decide⟩, ⟨19, by decide⟩, [], some 14, ⟨179, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨18, by decide⟩, [7], none, ⟨180, by decide⟩⟩,
  ⟨⟨17, by decide⟩, ⟨19, by decide⟩, [7], none, ⟨181, by decide⟩⟩,
  ⟨⟨19, by decide⟩, ⟨18, by decide⟩, [], none, ⟨182, by decide⟩⟩
]

def comparison (i : Fin 190) : Comparison 20 183 :=
  recoveredComparisons.getD i.val
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, [], none, ⟨0, by decide⟩⟩

def certificate : Certificate 20 183 190 :=
  ⟨«prefix», positiveSeed, positiveTail, negativeWitness, comparison⟩

def archivePositiveIntegers : List Nat := [196, 887, 1675, 7436, 13783, 52514, 94039, 187088, 1067869, 10755470, 18211171]

def archiveNegativeIntegerLists : List (List Nat) := [
  [292060, 352352, 605605, 1112111],
  [17920200, 18123171, 35255352, 60610605, 111212211, 223424322],
  [172000, 172271],
  [962001, 1062270, 1784871],
  [9201, 10230, 13431],
  [9209, 18238, 101519, 1016620, 1282721, 2555542, 5011094, 9912199],
  [20, 22],
  [932000, 932239],
  [9200, 9229],
  [2930060, 3530452, 6070805, 11151511, 22666622],
  [4200, 4224],
  [6200, 6226],
  [7200, 7227],
  [9206, 15235, 68486],
  [1200, 1221],
  [2937060, 3544452, 6088905, 11187711, 22965822, 45822744, 90545598, 180100107, 881101188],
  [29370060, 35377452, 60854805, 111700611, 227707722],
  [5200, 5225],
  [293060, 353452, 607805, 1116511, 2272622, 4535344, 8970698, 17931496, 87345467, 163799845, 712797206, 1315594423, 4560549554, 9120000208, 17140000427, 89540004598],
  [1793200200, 1813224171, 3527447352, 6064894605, 11129879211, 22427771322, 44745543744, 89480098488, 177969106986, 867571076757, 1625241252525, 6877762677786],
  [17320000, 17322371],
  [96320001, 106322370, 179545971],
  [932001, 1032240, 1454541],
  [2970060, 3570852, 6151605, 11213121, 23344332],
  [3200, 3223],
  [93320000, 93322339],
  [29060, 35152, 60305, 110611, 226622],
  [432000, 432234],
  [632000, 632236],
  [732000, 732237],
  [932006, 1532245, 6954596],
  [132000, 132231],
  [29760, 36552, 62115, 113241, 255552],
  [99320070, 106322469, 1070546070, 1776996771],
  [532000, 532235],
  [2960, 3652, 6215, 11341, 25652],
  [179100, 181071, 351252, 603405, 1107711, 2284722, 4559544, 9019098, 17928207, 88211178, 175322466, 839546037, 1570191975, 7362102726, 13634115363, 49985258994],
  [969101, 1071070, 1772771],
  [9911, 11110, 12221],
  [9919, 19118, 100309, 1003310, 1136311],
  [91, 110, 121],
  [1795200, 1821171, 3532452, 6074805, 11159511, 22754622, 45400344, 89700798],
  [9910, 10109, 100210, 112211],
  [1790200, 1811171, 3522352, 6054605, 11119111, 22310222, 44511544],
  [4910, 5104, 9119],
  [6910, 7106, 13123, 45254],
  [7910, 8107, 15125, 67276],
  [9916, 16115, 67276],
  [1910, 2101, 3113],
  [1797200, 1825171, 3540452, 6080905, 11171711, 22888822],
  [17970200, 18178171, 35365352, 60721705, 111434411, 225868522],
  [5910, 6105, 11121, 23232],
  [2932910060, 3533102452, 6075115805, 11160231511, 22673437622],
  [96991201, 107211170, 178323871],
  [999121, 1121120, 1332331],
  [1770000, 1770771],
  [9912, 12111, 23232],
  [17500, 18071, 35152, 60305, 110611, 226622],
  [999120, 1021119, 10132320, 12455421],
  [17000, 17071],
  [499120, 521114, 932239],
  [699120, 721116, 1332243, 4754574],
  [799120, 821117, 1532245, 6954596],
  [999126, 1621125, 6832386],
  [199120, 221111, 332233],
  [17700, 18471, 35952, 61905, 112821, 241032, 471174],
  [177000, 177771],
  [599120, 621115, 1132241, 2554552],
  [1700, 1771],
  [99751, 115550, 171061, 331232, 563365],
  [9670001, 10670770, 18378371, 35765752, 61522505, 112045021, 232585232],
  [961799120001, 1061821117170, 1778932398771],
  [96501, 107070, 177771],
  [9635001, 10640370, 17944971],
  [96001, 106070, 176671],
  [9697201, 10725170, 17877871],
  [69750, 75546, 140103, 441144],
  [79750, 85547, 160105, 661166],
  [99756, 165555, 721116, 1332243, 4754574],
  [19750, 25541, 40093, 79097],
  [96701, 107470, 182171, 353452, 607805, 1116511, 2272622, 4535344, 8970698, 17931496, 87345467, 163799845, 712797206, 1315594423, 4560549554, 9120000208, 17140000427, 89540004598],
  [9997570, 10755569, 107311270, 179424971],
  [59750, 65545, 120101, 221122],
  [9601, 10670, 18271, 35552, 61105, 111221, 233332],
  [97001, 107080, 187781],
  [9497201, 10525150, 15677651],
  [951, 1110, 1221],
  [93501, 104040, 144441],
  [901, 1010, 1111],
  [99721, 112520, 137731],
  [9941, 11440, 15851],
  [991, 1190, 2101, 3113],
  [981, 1170, 1881],
  [97991201, 108211180, 189323981],
  [971, 1150, 1661],
  [9701, 10780, 19481, 37972, 65945, 120901, 229922],
  [5697500, 5755465, 11401040, 15411451],
  [700, 707],
  [9370000, 9370739],
  [97000, 97079],
  [909, 1818, 9999],
  [47000, 47074],
  [67000, 67076],
  [77000, 77077],
  [97006, 157085, 737836, 1376573, 5133304, 9166619],
  [979, 1958, 10549, 105050, 155551],
  [9709, 18788, 107569, 1073270, 1796971],
  [57000, 57075],
  [99, 198, 1089, 10890, 20691, 40293, 79497],
  [5, 10, 11],
  [350, 403, 707],
  [9779009, 18788788, 107577569, 1073353270, 1796886971],
  [972, 1251, 2772],
  [94, 143, 484],
  [9, 18, 99],
  [8, 16, 77],
  [196975010, 207554701, 315010403, 619020916],
  [7, 14, 55],
  [70, 77],
  [59860, 66755, 122521, 247742],
  [29327900060, 35328872452, 60756754805, 111602520511, 226627726622],
  [950, 1009, 10010, 11011],
  [93000, 93039],
  [450, 504, 909],
  [650, 706, 1313, 4444],
  [750, 807, 1515, 6666],
  [956, 1615, 6776],
  [150, 201, 303],
  [9695501, 10751470, 18167171, 35343352, 60677705, 111455311, 225009422, 449909944],
  [937000, 937739],
  [550, 605, 1111],
  [9300, 9339],
  [900, 909],
  [43500, 44034, 87078],
  [9940, 10439, 103840, 152141, 293392],
  [990, 1089, 10890, 20691, 40293, 79497],
  [93506, 154045, 694496],
  [13500, 14031, 27072],
  [970, 1049, 10450, 15851],
  [9700, 9779],
  [53500, 54035, 107080, 187781],
  [90, 99],
  [400, 404],
  [600, 606],
  [906, 1515, 6666],
  [100, 101],
  [97709, 188488, 1073369, 10707070, 17777771],
  [977009, 1877788, 10755569, 107311270, 179424971],
  [500, 505],
  [4940, 5434, 9779],
  [79720, 82517, 154045, 694496],
  [99726, 162525, 687786],
  [19720, 22511, 34033, 67076],
  [470, 544, 989],
  [4700, 4774],
  [59720, 62515, 114041, 254452],
  [40, 44],
  [690, 786, 1473, 5214, 9339],
  [680, 766, 1433, 4774],
  [1940, 2431, 3773],
  [670, 746, 1393, 5324, 9559],
  [6700, 6776],
  [5940, 6435, 11781, 30492, 59895],
  [60, 66],
  [780, 867, 1635, 6996],
  [77991200, 78211177, 155322464, 619546015, 1130191931, 2522102242, 4944114494],
  [770, 847, 1595, 7546, 14003, 44044],
  [7700, 7777],
  [590, 685, 1271, 2992],
  [180, 261, 423, 747],
  [976, 1655, 7216, 13343, 47674],
  [99870, 107769, 1075470, 1821171, 3532452, 6074805, 11159511, 22754622, 45400344, 89700798],
  [580, 665, 1231, 2552],
  [293280060, 353362452, 607625805, 1116152511, 2268668622],
  [170, 241, 383],
  [57991200, 58211175, 115322460, 179545971],
  [10, 11],
  [99770, 107569, 1073270, 1796971],
  [570, 645, 1191, 3102, 5115],
  [293270060, 353342452, 607585805, 1116171511, 2267887622],
  [5700, 5775],
  [2932700060, 3532772452, 6075544805, 11160000511, 22660006622],
  [50, 55]
]

def archiveNegativeIntegers (i : Fin 183) : List Nat :=
  archiveNegativeIntegerLists.getD i.val []

#print axioms certificate
end Agent104.DFASafety.TwentyStateLowerBound
