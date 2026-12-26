# Eight83 quotient and literal-index proof repair

The exact first original Eight83 compilation failed at five proof locations. The current repair preserves all public and private theorem headers, the support definition, every public proof byte, imports, options, and the complete literal audit.

1. incoming_p10_nine: split the actual bit b. The b=0 equation forces x=9 and c=0. The b=1 equation forces x=8, whose reflected quotient is zero since c<=1, contradicting b=1.
2. grand_tenth_cases: derive the reflected quotient's zero/one cover, then reduce a9/10 and the delayed modulo in each of the two original a9 branches. The remaining constraints give x=7 or16.
3. grand_eleventh_cases: explicitly reduce the low quotient at7 or16, and expose the reflected quotient's zero/one cover. The four resulting linear/modulo goals give y=2 or11.
4. same_future_six_seven_bound: give the existing actual reflected recurrence the literal N-11 type before applying the sub-ten quotient lemma. This joins the same carry that its bound refers to.
5. incoming_seventeen_eighteen_cut: type the actual A-to-P emission at column12, then use the already-derived positive delayed summand by Nat.le_trans and Nat.le_add_left. No extra witness, width, or carry assumption is introduced.

The repaired source has not been compiled. No finite table or model was evaluated. The root's separate Eight84 admission must precede any future consumer gate; its already-successful proof stages must not be repeated.
