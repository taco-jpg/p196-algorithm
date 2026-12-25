# SAME first-exit uniqueness for the retained EvenSource witness

Status: source-only argument; no new module, audit, native run, or lane is created.

Accepted strict-bound source:
75306eeac42b7d9a5d56099e008722fa9884cabf,
ZeroGapMarkerState21EvenCentre.physical_four_marker_source_strict_centre_exit.

Accepted retained-witness source:
29c0c9611580a773271b3779cf2d9f3598433416,
ZeroGapMarkerState21EvenSourceCentre.physical_four_marker_even_source_centre_exit.

Both construct the same literal rows from q 和 L:
g := nextColumns q L; W := nextWidth q L;
e := nextColumns g W; N := nextWidth g W.
Both use the same start u=j+2. Their existential exit witnesses coincide because each is a non-nine coefficient preceded only by nines from u.

If retained witness v were below strict-bound witness w, w's nine strip would give e v=9, contradicting v's non-nine clause. If w<v, v's nine strip would give e w=9, contradicting w's non-nine clause. Thus v=w.

The following uncompiled helper snippet records the entire argument:

```lean
private theorem first_non_nine_unique
    (e : Nat → Nat) (u v w : Nat)
    (hv0 : u ≤ v) (hw0 : u ≤ w)
    (hv : e v ≠ 9) (hw : e w ≠ 9)
    (hstripV : ∀ i, u ≤ i → i < v → e i = 9)
    (hstripW : ∀ i, u ≤ i → i < w → e i = 9) :
    v = w := by
  by_cases hvw : v < w
  · exact False.elim (hv (hstripW v hv0 hvw))
  · by_cases hwv : w < v
    · exact False.elim (hw (hstripV w hw0 hwv))
    · omega
```

At the caller, retain the existing29c0 witness 和 all its clauses. Invoke accepted753 with the SAME q,L,j,physical histories,three terminal-zero carries,final-small premise 和 e(j+1)=4. Extract w,its lower bound,its strict bound,its non-nine clause 和 its open nine strip. Apply the helper with u=j+2. Rewrite only the scalar strict bound along v=w:

```lean
have hvw : v = w :=
  first_non_nine_unique e (j+2) v w hv0 hw0 hv hw hstripV hstripW
have hstrict : 2*v < L := by
  simpa only [hvw] using hwStrict
```

No unsupported identification of independent existential witnesses is needed. The rows are definitionally the same finite functions; no choice of a new source or numerical orbit is involved. The open strip bounds cover both strict-order cases, including an empty strip with v=u.

A future consumer using753 must import its accepted module or an existing module that imports it. The current generic modulo9 source remains on its agreed sole EvenSource dependency; this note does not silently add753 to that gate or alter its frozen public conclusions.
