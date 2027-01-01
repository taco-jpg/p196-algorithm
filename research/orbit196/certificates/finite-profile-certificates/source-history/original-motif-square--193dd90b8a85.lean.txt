import P196.OriginalMotifSquare
open Agent107.FoldedTransducer P196.OriginalForwardImage P196.OriginalMotifCertificate
open P196.OriginalMotifSquare
set_option autoImplicit false
set_option Elab.async false

example : ∀ {B X Y : List Nat} {s t : State}
    (hne : B ≠ []) (h1 : PairPath s B X t) (h2 : PairPath t B Y s),
    s = t ∧ X = Y :=
  @P196.OriginalMotifSquare.two_block_return

example : ∀ {s t : State} {A B ys : List Nat}
    (hp : PairPath s (A ++ B) ys t),
    ∃ u X Y, ys = X ++ Y ∧ PairPath s A X u ∧ PairPath u B Y t :=
  @P196.OriginalMotifSquare.pairPath_split

example : ∀ {s : State} {B ys : List Nat}
    (hne : B ≠ []) (hp : PairPath s (B ++ B) ys s),
    ∃ X, ys = X ++ X ∧ PairPath s B X s :=
  @P196.OriginalMotifSquare.square_loop

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (B : List Nat) (hne : B ≠ [])
    (hB : a.motif = B ++ B) (hb : e.bridge = []),
    ∃ X, b.motif = X ++ X ∧ PairPath e.port B X e.port :=
  @P196.OriginalMotifSquare.motif_edge_square_output

example : ∀ (f : Frame) (B : List Nat),
    Frame :=
  @P196.OriginalMotifSquare.halfFrame

example : ∀ (a : Frame) (B : List Nat) (k : Nat)
    (hB : a.motif = B ++ B),
    (halfFrame a B).word (2*k+1) = a.word k :=
  @P196.OriginalMotifSquare.square_word_reparam

example : ∀ {a b : Frame} (e : MotifEdge a b)
    (B : List Nat) (hne : B ≠ [])
    (hB : a.motif = B ++ B) (hb : e.bridge = [])
    (hl : e.leftAdded = 0),
    ∃ X, b.motif = X ++ X ∧
      ∃ d : MotifEdge (halfFrame a B) (halfFrame b X),
        d.added = 2*e.added ∧ d.port = e.port ∧
        d.finish = e.finish :=
  @P196.OriginalMotifSquare.square_edge_halves

#print axioms P196.OriginalMotifSquare.square_word_reparam
#print axioms P196.OriginalMotifSquare.square_edge_halves
#print axioms P196.OriginalMotifSquare.two_block_return
#print axioms P196.OriginalMotifSquare.pairPath_split
#print axioms P196.OriginalMotifSquare.square_loop
#print axioms P196.OriginalMotifSquare.motif_edge_square_output
