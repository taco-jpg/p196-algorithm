# The complete incoming row exists

Status: numerical fixed-word query complete; two Lean modules and eleven
full-type imported audit assertions are source-complete and native pending.
No P196 verdict or original196 membership is claimed.

## Fixed input and exhaustive one-row query

The target is the SAME width33 paired coefficient word with half
`[5,14,3,13,7,11,7,9,10,1,0,2,1,9,4,18]`, centre14, and mirrored half. It is
bound to original witness SHA256
`51580bfe47d2d505e0548c712d2926ac7f2ed808e7a075e8d9524f7dc2c0292e`.

The single port starts at nongrowth carry0 and enumerates source coefficients
0..18 at each of the sixteen paired positions. It does not independently
complete a prefix or substitute a different target centre. The accepted
original `inverseStep` and `inverse_step_complete` APIs are reused in Lean.
The diagnostic uses the same pinned original transition/terminal semantics.

The complete query has20 layered states and19 edges. The first thirteen
positions have one state per layer; the last three have two. At the centre,
all twenty combinations of final state and source digit0..9 are checked.
There is exactly one admissible match: inlet1 and source centre16, whose
centre digit is8. Its normalized source residue is0.

The zero-inlet terminal would require an odd source centre and is rejected
by the original terminal predicate's even-centre condition. The Lean finite
certificate retains this condition. It does not treat arbitrary bounded
coefficients as canonical odd-width centres.

The new generic `source_center_forced` endpoint states that ANY admissible
width33 nongrowth source producing this exact half and centre must itself
have coefficient16 at its centre. The query does not assert uniqueness of
the source's ordinary decimal digit assignment.

## Concrete ordinary predecessor

The successful saved path has source half
`[2,17,1,6,13,15,3,4,15,0,0,1,0,14,11,18]` and centre16. A canonical digit
realization gives:

```
180046006000052989990100943996191
371745355001152979240101544636272
644381800102195958491202098183445
```

The first arrow is a nongrowing original reverse-add step at width33. The
middle integer's complete coefficient word is exactly the fixed target.
The third integer is the already saved row1 of the original thirteen-clock
control, whose seed is `150402001000000979491201997979394`.

Only these two NEW numeric joins were calculated by the reconstruction
script. It copies the saved downstream values without evaluating them again.
The complete source is canonical, has prefix`[2,17,1]`, and has residues0
modulo11 and2 modulo9. All states, edges, parent choices, terminal checks,
input witness, raw query stdout/stderr, execution receipt, and reconstruction
script are preserved.

## Lean merge without downstream recomputation

The new ordinary control proves its first two canonical rows, exact full
input/output coefficient words, incoming numeric step, carry0, and every
column of the incoming physical join. Equality of the complete coefficient
words then invokes the already accepted `step_eq_word_value` theorem: the
middle integer and the existing control seed have the same next ordinary
integer, regardless of their different digit assignments.

The public `merged_tail` theorem transports all subsequent iterates by
induction:

```
orbit newSeed (k+2) = orbit existingControlSeed (k+1).
```

The existing control's first-palindrome theorem then gives first palindrome
at step15, after separately checking that the two newly introduced rows are
not palindromes. No existing downstream trajectory is independently reproved.

## Scope and pending verification

This is an ordinary complete14-ancestry control at m14. It survives the
required incoming head2/prefix`[2,17,1]` restriction and the complete centre
constraint. It remains below the stronger original196 m-bound and is not a
counterexample to P196. The seven growing-fourteenth-prefix restriction in
the separate checkpoint concerns another branch and is unchanged.

The original single-port API dependency has genuine accepted source/object
bindings from run51687877016. The new thirteen-clock control dependency is
being source-frozen by its owner and must receive genuine acceptance before
the dependent ordinary-control module is accepted. No object, checker exit,
or proof acceptance is synthesized in this packet.
