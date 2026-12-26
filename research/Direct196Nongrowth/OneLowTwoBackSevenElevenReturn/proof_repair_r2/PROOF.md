# SevenElevenReturn R2: exact observed strict-linter repair

The complete original compile log contains eleven `unnecessarySimpa` errors, at lines540,545,548,554,557,703,706,709,721,724,727. The whole log is preserved; there is no additional error category. The original compile exited1 and produced no replay or audit credit.

Each reported line has the form `simpa only [actual equalities] using (show fixed numeral division equality from rfl)`. The repair uses `simp only [the same equalities]`. The same actual values are rewritten and the same closed numeral equality is discharged by definitional reduction. No hypothesis, scalar case, row equation or result changes.

Five sites are in `actual_low_one_zero_zero_three_backs`; six are in `physical_five_one_low_nine`. The other thirty original helper bodies remain exact. Both complete public types and the entire22/32 audit are byte-identical to the failed source packet. Imports, all options and the original8GiB/1200s/thread1/warningAsError profile remain unchanged. No linter is disabled.

The exact original source, helper bodies, prior metadata, generator, source-data report, raw compile log, stage receipt and Root original result are preserved. The new source is reproduced from an eleven-line inverse-bound recipe and the unchanged source builder. This is a source repair only; Root owns the fresh native attempt and admission.
