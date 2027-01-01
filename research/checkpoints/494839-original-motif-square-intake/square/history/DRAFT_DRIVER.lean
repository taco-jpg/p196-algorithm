import P196.OriginalMotifSquare
open Agent107.FoldedTransducer P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifSquare
set_option autoImplicit false
example {B X Y : List Nat} {s t : State}
    (hne : B ≠ []) (h1 : PairPath s B X t) (h2 : PairPath t B Y s) :
    s = t ∧ X = Y := two_block_return hne h1 h2
example {s t : State} {A B ys : List Nat}
    (hp : PairPath s (A ++ B) ys t) :
    ∃ u X Y, ys = X ++ Y ∧ PairPath s A X u ∧ PairPath u B Y t :=
  pairPath_split hp
example {s : State} {B ys : List Nat} (hne : B ≠ [])
    (hp : PairPath s (B ++ B) ys s) :
    ∃ X, ys = X ++ X ∧ PairPath s B X s := square_loop hne hp
example {a b : Frame} (e : MotifEdge a b) (B : List Nat)
    (hne : B ≠ []) (hB : a.motif = B ++ B) (hb : e.bridge = []) :
    ∃ X, b.motif = X ++ X ∧ PairPath e.port B X e.port :=
  motif_edge_square_output e B hne hB hb
#print axioms two_block_return
#print axioms pairPath_split
#print axioms square_loop
#print axioms motif_edge_square_output

example (a : Frame) (B : List Nat) (k : Nat)
    (hB : a.motif = B ++ B) :
    (halfFrame a B).word (2*k+1) = a.word k :=
  square_word_reparam a B k hB
example {a b : Frame} (e : MotifEdge a b)
    (B : List Nat) (hne : B ≠ []) (hB : a.motif = B ++ B)
    (hb : e.bridge = []) (hl : e.leftAdded = 0) :
    ∃ X, b.motif = X ++ X ∧
      ∃ d : MotifEdge (halfFrame a B) (halfFrame b X),
        d.added = 2*e.added ∧ d.port = e.port ∧ d.finish = e.finish :=
  square_edge_halves e B hne hB hb hl
#print axioms square_word_reparam
#print axioms square_edge_halves
