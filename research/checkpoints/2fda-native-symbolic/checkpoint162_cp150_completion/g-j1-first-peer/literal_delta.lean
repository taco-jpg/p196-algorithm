{
  "schema": "p196-independent-literal-audit-alpha-print-correction-v1",
  "reviewer": "construction",
  "scope": "First 52ed source only; no source edit",
  "original": {
    "pin": {
      "blob": "91f8eb630bfc5a9d769668669d37cf6f2bfda66d",
      "sha256": "e9dd7788a936415930e57d73bd75e2c42d962a96d885f04c19d7a9e8988e81ad",
      "bytes": 2640
    },
    "complete_text": "import P196.Actual196C2EmittedZeroOneCarryObstruction\n\nopen Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge\nopen SevenColumnProjection SevenColumn\nopen Actual196OneGrowthFirstHitWord\nopen Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow\nopen Actual196C2BZeroEmittedWindowScalar Actual196C2BZeroZeroOneScalar\nopen Actual196C2EmittedZeroOneCarryObstruction\n\nset_option autoImplicit false\n\nexample : ∀ (K V J L : Nat) (hK : 8≤K)\n    (hKV : K+1=V) (hVJ : V+1=J) (hJL : J+1=L)\n    (w z y bd v u q r h a f e p : Nat → Nat)\n    (frame : EmittedNineFrame K V J w z y bd v u)\n    (word : EmittedNineWordFrame L J p e f a h r q u)\n    (hw : Admissible K w)\n    (hz : Admissible V z) (hy : Admissible V y)\n    (hbd : Admissible V bd) (hv : Admissible V v)\n    (hu : Admissible J u) (hq : Admissible J q)\n    (hr : Admissible J r) (hh : Admissible J h)\n    (ha : Admissible L a) (hf : Admissible L f)\n    (he : Admissible L e) (hp : Admissible L p)\n    (hw5 : w 5=8) (hwc6 : DecimalDigits.carry w 6=0)\n    (hw6bound : w 6≤12)\n    (hqp : wordPrefix q 4=[2,13,9,3])\n    (hrp : wordPrefix r 4=[5,6,9,7])\n    (hhp : wordPrefix h 4=[10,12,18,15])\n    (hap : wordPrefix a 4=[1,4,12,15])\n    (hfp : wordPrefix f 3=[2,9,5])\n    (hep : wordPrefix e 3=[4,18,11])\n    (hpp : wordPrefix p 3=[9,17,3])\n    (hwg : DecimalDigits.carry w K=1)\n    (hzn : DecimalDigits.carry z V=0)\n    (hyn : DecimalDigits.carry y V=0)\n    (hbdn : DecimalDigits.carry bd V=0)\n    (hvg : DecimalDigits.carry v V=1)\n    (hun : DecimalDigits.carry u J=0)\n    (hqn : DecimalDigits.carry q J=0)\n    (hrn : DecimalDigits.carry r J=0)\n    (hhg : DecimalDigits.carry h J=1)\n    (han : DecimalDigits.carry a L=0)\n    (hfn : DecimalDigits.carry f L=0)\n    (hen : DecimalDigits.carry e L=0)\n    (hpg : DecimalDigits.carry p L=1)\n    (hwz : ∀ i, i<V → nextColumns w K i=z i)\n    (hzy : ∀ i, i<V → nextColumns z V i=y i)\n    (hybd : ∀ i, i<V → nextColumns y V i=bd i)\n    (hbdv : ∀ i, i<V → nextColumns bd V i=v i)\n    (hvu : ∀ i, i<J → nextColumns v V i=u i)\n    (huq : ∀ i, i<J → nextColumns u J i=q i)\n    (hqr : ∀ i, i<J → nextColumns q J i=r i)\n    (hrh : ∀ i, i<J → nextColumns r J i=h i)\n    (hha : ∀ i, i<L → nextColumns h J i=a i)\n    (haf : ∀ i, i<L → nextColumns a L i=f i)\n    (hfe : ∀ i, i<L → nextColumns f L i=e i)\n    (hepmap : ∀ i, i<L → nextColumns e L i=p i)\n    (hword : LowGrowthWord (nextColumns p L) (L+1))\n    (hzero : u 5=0),\n    False :=\n  @Actual196C2EmittedZeroOneCarryObstruction.emitted_zero_one_impossible\n\n#print axioms Actual196C2EmittedZeroOneCarryObstruction.emitted_zero_one_impossible\n"
  },
  "current": {
    "pin": {
      "blob": "0eccad7a86fac5063dfeb8452ce547b36e1003b8",
      "sha256": "12eff9de139a71bc65a3af75a9d2a2b804d79a42a681ba7e2fb6cd6013f3afcd",
      "bytes": 2758
    },
    "complete_text": "import P196.Actual196C2EmittedZeroOneCarryObstruction\n\nopen Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge\nopen SevenColumnProjection SevenColumn\nopen Actual196OneGrowthFirstHitWord\nopen Actual196C2BZeroEmittedNine Actual196C2BZeroEmittedWindow\nopen Actual196C2BZeroEmittedWindowScalar Actual196C2BZeroZeroOneScalar\nopen Actual196C2EmittedZeroOneCarryObstruction\n\nset_option autoImplicit false\nset_option pp.maxDepth 1000000\nset_option pp.maxSteps 1000000\n\nexample : ∀ (K V J L : Nat) (_hK : 8≤K)\n    (_hKV : K+1=V) (_hVJ : V+1=J) (_hJL : J+1=L)\n    (w z y bd v u q r h a f e p : Nat → Nat)\n    (_frame : EmittedNineFrame K V J w z y bd v u)\n    (_word : EmittedNineWordFrame L J p e f a h r q u)\n    (_hw : Admissible K w)\n    (_hz : Admissible V z) (_hy : Admissible V y)\n    (_hbd : Admissible V bd) (_hv : Admissible V v)\n    (_hu : Admissible J u) (_hq : Admissible J q)\n    (_hr : Admissible J r) (_hh : Admissible J h)\n    (_ha : Admissible L a) (_hf : Admissible L f)\n    (_he : Admissible L e) (_hp : Admissible L p)\n    (_hw5 : w 5=8) (_hwc6 : DecimalDigits.carry w 6=0)\n    (_hw6bound : w 6≤12)\n    (_hqp : wordPrefix q 4=[2,13,9,3])\n    (_hrp : wordPrefix r 4=[5,6,9,7])\n    (_hhp : wordPrefix h 4=[10,12,18,15])\n    (_hap : wordPrefix a 4=[1,4,12,15])\n    (_hfp : wordPrefix f 3=[2,9,5])\n    (_hep : wordPrefix e 3=[4,18,11])\n    (_hpp : wordPrefix p 3=[9,17,3])\n    (_hwg : DecimalDigits.carry w K=1)\n    (_hzn : DecimalDigits.carry z V=0)\n    (_hyn : DecimalDigits.carry y V=0)\n    (_hbdn : DecimalDigits.carry bd V=0)\n    (_hvg : DecimalDigits.carry v V=1)\n    (_hun : DecimalDigits.carry u J=0)\n    (_hqn : DecimalDigits.carry q J=0)\n    (_hrn : DecimalDigits.carry r J=0)\n    (_hhg : DecimalDigits.carry h J=1)\n    (_han : DecimalDigits.carry a L=0)\n    (_hfn : DecimalDigits.carry f L=0)\n    (_hen : DecimalDigits.carry e L=0)\n    (_hpg : DecimalDigits.carry p L=1)\n    (_hwz : ∀ i, i<V → nextColumns w K i=z i)\n    (_hzy : ∀ i, i<V → nextColumns z V i=y i)\n    (_hybd : ∀ i, i<V → nextColumns y V i=bd i)\n    (_hbdv : ∀ i, i<V → nextColumns bd V i=v i)\n    (_hvu : ∀ i, i<J → nextColumns v V i=u i)\n    (_huq : ∀ i, i<J → nextColumns u J i=q i)\n    (_hqr : ∀ i, i<J → nextColumns q J i=r i)\n    (_hrh : ∀ i, i<J → nextColumns r J i=h i)\n    (_hha : ∀ i, i<L → nextColumns h J i=a i)\n    (_haf : ∀ i, i<L → nextColumns a L i=f i)\n    (_hfe : ∀ i, i<L → nextColumns f L i=e i)\n    (_hepmap : ∀ i, i<L → nextColumns e L i=p i)\n    (_hword : LowGrowthWord (nextColumns p L) (L+1))\n    (_hzero : u 5=0),\n    False :=\n  @Actual196C2EmittedZeroOneCarryObstruction.emitted_zero_one_impossible\n\n#print axioms Actual196C2EmittedZeroOneCarryObstruction.emitted_zero_one_impossible\n"
  },
  "edits": [
    {
      "before": "(hK :",
      "after": "(_hK :",
      "occurrences": 1,
      "name": "hK",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hKV :",
      "after": "(_hKV :",
      "occurrences": 1,
      "name": "hKV",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hVJ :",
      "after": "(_hVJ :",
      "occurrences": 1,
      "name": "hVJ",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hJL :",
      "after": "(_hJL :",
      "occurrences": 1,
      "name": "hJL",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(frame :",
      "after": "(_frame :",
      "occurrences": 1,
      "name": "frame",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(word :",
      "after": "(_word :",
      "occurrences": 1,
      "name": "word",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hw :",
      "after": "(_hw :",
      "occurrences": 1,
      "name": "hw",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hz :",
      "after": "(_hz :",
      "occurrences": 1,
      "name": "hz",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hy :",
      "after": "(_hy :",
      "occurrences": 1,
      "name": "hy",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hbd :",
      "after": "(_hbd :",
      "occurrences": 1,
      "name": "hbd",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hv :",
      "after": "(_hv :",
      "occurrences": 1,
      "name": "hv",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hu :",
      "after": "(_hu :",
      "occurrences": 1,
      "name": "hu",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hq :",
      "after": "(_hq :",
      "occurrences": 1,
      "name": "hq",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hr :",
      "after": "(_hr :",
      "occurrences": 1,
      "name": "hr",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hh :",
      "after": "(_hh :",
      "occurrences": 1,
      "name": "hh",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(ha :",
      "after": "(_ha :",
      "occurrences": 1,
      "name": "ha",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hf :",
      "after": "(_hf :",
      "occurrences": 1,
      "name": "hf",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(he :",
      "after": "(_he :",
      "occurrences": 1,
      "name": "he",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hp :",
      "after": "(_hp :",
      "occurrences": 1,
      "name": "hp",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hw5 :",
      "after": "(_hw5 :",
      "occurrences": 1,
      "name": "hw5",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hwc6 :",
      "after": "(_hwc6 :",
      "occurrences": 1,
      "name": "hwc6",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hw6bound :",
      "after": "(_hw6bound :",
      "occurrences": 1,
      "name": "hw6bound",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hqp :",
      "after": "(_hqp :",
      "occurrences": 1,
      "name": "hqp",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hrp :",
      "after": "(_hrp :",
      "occurrences": 1,
      "name": "hrp",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hhp :",
      "after": "(_hhp :",
      "occurrences": 1,
      "name": "hhp",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hap :",
      "after": "(_hap :",
      "occurrences": 1,
      "name": "hap",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hfp :",
      "after": "(_hfp :",
      "occurrences": 1,
      "name": "hfp",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hep :",
      "after": "(_hep :",
      "occurrences": 1,
      "name": "hep",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hpp :",
      "after": "(_hpp :",
      "occurrences": 1,
      "name": "hpp",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hwg :",
      "after": "(_hwg :",
      "occurrences": 1,
      "name": "hwg",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hzn :",
      "after": "(_hzn :",
      "occurrences": 1,
      "name": "hzn",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hyn :",
      "after": "(_hyn :",
      "occurrences": 1,
      "name": "hyn",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hbdn :",
      "after": "(_hbdn :",
      "occurrences": 1,
      "name": "hbdn",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hvg :",
      "after": "(_hvg :",
      "occurrences": 1,
      "name": "hvg",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hun :",
      "after": "(_hun :",
      "occurrences": 1,
      "name": "hun",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hqn :",
      "after": "(_hqn :",
      "occurrences": 1,
      "name": "hqn",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hrn :",
      "after": "(_hrn :",
      "occurrences": 1,
      "name": "hrn",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hhg :",
      "after": "(_hhg :",
      "occurrences": 1,
      "name": "hhg",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(han :",
      "after": "(_han :",
      "occurrences": 1,
      "name": "han",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hfn :",
      "after": "(_hfn :",
      "occurrences": 1,
      "name": "hfn",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hen :",
      "after": "(_hen :",
      "occurrences": 1,
      "name": "hen",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hpg :",
      "after": "(_hpg :",
      "occurrences": 1,
      "name": "hpg",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hwz :",
      "after": "(_hwz :",
      "occurrences": 1,
      "name": "hwz",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hzy :",
      "after": "(_hzy :",
      "occurrences": 1,
      "name": "hzy",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hybd :",
      "after": "(_hybd :",
      "occurrences": 1,
      "name": "hybd",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hbdv :",
      "after": "(_hbdv :",
      "occurrences": 1,
      "name": "hbdv",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hvu :",
      "after": "(_hvu :",
      "occurrences": 1,
      "name": "hvu",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(huq :",
      "after": "(_huq :",
      "occurrences": 1,
      "name": "huq",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hqr :",
      "after": "(_hqr :",
      "occurrences": 1,
      "name": "hqr",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hrh :",
      "after": "(_hrh :",
      "occurrences": 1,
      "name": "hrh",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hha :",
      "after": "(_hha :",
      "occurrences": 1,
      "name": "hha",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(haf :",
      "after": "(_haf :",
      "occurrences": 1,
      "name": "haf",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hfe :",
      "after": "(_hfe :",
      "occurrences": 1,
      "name": "hfe",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hepmap :",
      "after": "(_hepmap :",
      "occurrences": 1,
      "name": "hepmap",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hword :",
      "after": "(_hword :",
      "occurrences": 1,
      "name": "hword",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "(hzero :",
      "after": "(_hzero :",
      "occurrences": 1,
      "name": "hzero",
      "qualification": "Unused proof binder in literal forall type only; mathematical proposition unchanged."
    },
    {
      "before": "set_option autoImplicit false\n",
      "after": "set_option autoImplicit false\nset_option pp.maxDepth 1000000\nset_option pp.maxSteps 1000000\n",
      "occurrences": 1,
      "qualification": "Audit-output settings only; bound the later imported #check printing explicitly to avoid the independently measured085 f322 ellipsis. No source theorem, linter or proof-resource limit change."
    }
  ],
  "checks": {
    "all_names_single_in_literal_type": true,
    "reverse_literal_exact": true,
    "body_suffix_exact": true,
    "length_delta": 118,
    "expected_length_delta": 118,
    "source_unchanged": {
      "blob": "52ed1e9c58d81279af62e8751e22e33d41e31115",
      "sha256": "924c234c50925393f1d9c2f8390293a785ded97db5ddbfbfc60c9b645373355c",
      "bytes": 29492
    },
    "linter_disabled": false,
    "print_options": {
      "maxDepth": 1000000,
      "maxSteps": 1000000
    },
    "entire_type_still_requires_native_output_validation": true
  },
  "operations": {
    "native_calls": 0,
    "old_author_runs": 0,
    "provider_runs": 0,
    "codecs": 0,
    "source_edits": 0
  },
  "findings": [
    {
      "classification": "STATIC_PRE_NATIVE_LITERAL_AUDIT_HYGIENE",
      "evidence_reference": "Measured085 unused hypothesis binder diagnostics preserved in a0dc4a518d6bd6b4606fdc039f5bafa933798ecd; no native failure attributed to this unentered source/audit",
      "status": "RESOLVED_IN_AUDIT_ONLY_SUCCESSOR"
    },
    {
      "classification": "AUDIT_PRINT_COMPLETENESS",
      "evidence_reference": "Root reports original085 f322 audit #check log contains a literal ellipsis after the eighth transition map; that original source/object passes its existing stages but complete printed type remains unverified.",
      "status": "PREPARED_EXPLICIT_PRINT_BOUNDS",
      "qualification": "No current52ed native failure or successful full output is inferred. Root validates the actual full output."
    }
  ],
  "historical_prepared_unpublished": {
    "alpha_only_audit": {
      "blob": "adae836a8c22f81ba240b4ed76cb4381433b630e",
      "sha256": "f9765f4ad06c85c1ac84e605331aa13cff5c89374fb757b3f21d50471c3bed3f",
      "bytes": 2696
    },
    "alpha_only_delta": {
      "blob": "3877008b5034f450af17019f9a4a7789d8f03743",
      "sha256": "9585472c9d8a666871f0423f88637097a3622cb5ad4407afe3db321dc4de3757",
      "bytes": 19297
    },
    "status": "SUPERSEDED_BEFORE_PUBLICATION; no native call"
  }
}
