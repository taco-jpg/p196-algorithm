#!/usr/bin/env python3
"""Restore accepted central-one custody for seven central-zero/control modules.

Usage: restore_inputs.py UNIFORM_DONOR HISTORY_DONOR CENTRALONE_DONOR RECEIPT
Old donor views are nested inside the one accepted central-one archive.
All immutable authority helpers are imported only for read-only validation.
No original main, compiler, kernel replay, network request, or source write runs here.
Only the genuine6535-byte central-one ledger is installed; no ledger union is made.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True

TOOLCHAIN = "leanprover/lean4:v4.19.0"

CONTROLS = [
    "lean/lean-toolchain",
    "lean/lakefile.toml",
    "lean/lake-manifest.json",
    "tools/verify.py",
    "tools/lean_source.py",
]

CONTROL_PINS = {
    "lean/lean-toolchain": "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea",
    "tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}

LEDGER = "lean/.lake/kernel-replay-ok.json"

FOUNDATION = "P196.Foundations.LychrelDigitSums"

APPLICATION_PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls"

APPLICATION_RUNTIME = "serotine90-nine-fifteen-central-zero-residual-controls"

APPLICATION_PROJECT = "Actual196ZeroGapNineFifteenCentralZeroResidualAndControls"

APPLICATION_WORKFLOW = ".github/workflows/research-serotine90-nine-fifteen-central-zero-residual-controls.yml"

APPLICATION_SUCCESS = "EXACT_ACCEPTED_CENTRAL_ZERO_RESIDUAL_INPUTS_READY"

APPLICATION_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry"
]

APPLICATION_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes": "d00d4dd338c89e4832f76d3c8c7e4f423bf8dfc6",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero": "9dfc373a04b86266dbc97c7d2f8b84f247fdca39",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero": "4e856a81294d0a0b7044431ddd2e83f3a0a28d07",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero": "eb458e4c00c9251bba7b956d6cd849b7fd2bde9f",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual": "a22b06089d81f64ae5acdc43bf3ca2f14151c3c9",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl": "c89b58670c4dffde1eb8fb9db0cd2d60e7ccd671",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry": "dde616c801b17d115d4cb6065dc1495658a30552"
}

APPLICATION_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes": [
        "Lean",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero": [
        "Lean",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero": [
        "Lean",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry": [
        "P196.Foundations.LychrelDigitSums"
    ]
}

APPLICATION_ENDPOINTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes.four_predecessor_central_zero_other_than_seventeen_sixteen_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero.growing_nine_entry_other_tail_central_zero_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero.nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero.actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual.actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl.six_row_growing_residual_history_control"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_cell_and_next",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_source_centre",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_later_centres"
    ]
}

APPLICATION_AUDITS = [
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes.four_predecessor_central_zero_other_than_seventeen_sixteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero.growing_nine_entry_other_tail_central_zero_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero.nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero.actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual.actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl.six_row_growing_residual_history_control",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_cell_and_next",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_source_centre",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_later_centres"
]

APPLICATION_SOURCE_AUDITS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes.four_predecessor_central_zero_other_than_seventeen_sixteen_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero.growing_nine_entry_other_tail_central_zero_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero.nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero.actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual.actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl.six_row_growing_residual_history_control"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_cell_and_next",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_source_centre",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_later_centres"
    ]
}

APPLICATION_STANDARD_IMPORTS = [
    "Std",
    "Lean"
]

APPLICATION_FRESH_DEPENDENCIES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl": [],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry": []
}

APPLICATION_PUBLIC_TYPES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes.four_predecessor_central_zero_other_than_seventeen_sixteen_impossible": "theorem four_predecessor_central_zero_other_than_seventeen_sixteen_impossible\n    (q a b p : Nat → Nat) (L j : Nat)\n    (hq : Admissible L q) (ha : Admissible (L+1) a)\n    (hb : Admissible (L+1) b) (hp : Admissible (L+1) p)\n    (hgeom : L+1 = 2*j+14) (hj : 14 ≤ j)\n    (hqG : carry q L = 1)\n    (haNG : carry a (L+1) = 0) (hbNG : carry b (L+1) = 0)\n    (hpNG : carry p (L+1) = 0)\n    (hqa : ∀ i, i < L+1 → nextColumns q L i = a i)\n    (hab : ∀ i, i < L+1 → nextColumns a (L+1) i = b i)\n    (hbp : ∀ i, i < L+1 → nextColumns b (L+1) i = p i)\n    (hpNine : p 1 = 9)\n    (hhead : nextColumns p (L+1) 0 = 9 ∧\n      nextColumns p (L+1) 1 = 9 ∧ nextColumns p (L+1) 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p (L+1) i = 9)\n    (hTail : nextColumns p (L+1) j = 4 ∧\n      ((nextColumns p (L+1) (j+1) = 8 ∧\n        (nextColumns p (L+1) (j+2) = 7 ∨\n         nextColumns p (L+1) (j+2) = 16)) ∨\n       (nextColumns p (L+1) (j+1) = 17 ∧\n        nextColumns p (L+1) (j+2) = 7)) ∧\n      nextColumns p (L+1) (j+3) = 5 ∧\n      nextColumns p (L+1) (j+4) = 9 ∧\n      nextColumns p (L+1) (j+5) = 13 ∧\n      nextColumns p (L+1) (j+6) = 2) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero.growing_nine_entry_other_tail_central_zero_impossible": "theorem growing_nine_entry_other_tail_central_zero_impossible\n    (b p : Nat → Nat) (B W j : Nat)\n    (hb : Admissible B b) (hp : Admissible W p)\n    (hj : 14 ≤ j)\n    (hbG : carry b B = 1) (hpNG : carry p W = 0)\n    (hw : nextWidth b B = W)\n    (hbp : ∀ i, i < W → nextColumns b B i = p i)\n    (hgeom : W = 2*j+14) (hpNine : p 1 = 9)\n    (hhead : nextColumns p W 0 = 9 ∧\n      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hTail : nextColumns p W j = 4 ∧\n      ((nextColumns p W (j+1) = 8 ∧\n        (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16)) ∨\n       (nextColumns p W (j+1) = 17 ∧\n        nextColumns p W (j+2) = 7)) ∧\n      nextColumns p W (j+3) = 5 ∧\n      nextColumns p W (j+4) = 9 ∧\n      nextColumns p W (j+5) = 13 ∧\n      nextColumns p W (j+6) = 2) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero.nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors": "theorem nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors\n    (q a b p : Nat → Nat) (Q A B W j : Nat)\n    (hq : Admissible Q q) (ha : Admissible A a)\n    (hb : Admissible B b) (hp : Admissible W p)\n    (hwQA : nextWidth q Q = A)\n    (hwAB : nextWidth a A = B)\n    (hwBP : nextWidth b B = W)\n    (hqa : ∀ i, i < A → nextColumns q Q i = a i)\n    (hab : ∀ i, i < B → nextColumns a A i = b i)\n    (hbp : ∀ i, i < W → nextColumns b B i = p i)\n    (hgeom : W = 2*j+14) (hj : 14 ≤ j)\n    (hpNG : carry p W = 0) (hpNine : p 1 = 9)\n    (hhead : nextColumns p W 0 = 9 ∧\n      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hTail : nextColumns p W j = 4 ∧\n      ((nextColumns p W (j+1) = 8 ∧\n        (nextColumns p W (j+2) = 7 ∨\n         nextColumns p W (j+2) = 16)) ∨\n       (nextColumns p W (j+1) = 17 ∧\n        nextColumns p W (j+2) = 7)) ∧\n      nextColumns p W (j+3) = 5 ∧\n      nextColumns p W (j+4) = 9 ∧\n      nextColumns p W (j+5) = 13 ∧\n      nextColumns p W (j+6) = 2) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero.actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible": "theorem actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible\n    (k : Nat) (d p : Nat → Nat) (W j : Nat)\n    (hcan : Canonical (orbit 196 k) d W)\n    (hrep : ∀ i, i < W → columnSum d W i = p i)\n    (hgeom : W = 2*j+14) (hj : 14 ≤ j)\n    (hpNine : p 1 = 9)\n    (hhead : nextColumns p W 0 = 9 ∧\n      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hTail : nextColumns p W j = 4 ∧\n      ((nextColumns p W (j+1) = 8 ∧\n        (nextColumns p W (j+2) = 7 ∨\n         nextColumns p W (j+2) = 16)) ∨\n       (nextColumns p W (j+1) = 17 ∧\n        nextColumns p W (j+2) = 7)) ∧\n      nextColumns p W (j+3) = 5 ∧\n      nextColumns p W (j+4) = 9 ∧\n      nextColumns p W (j+5) = 13 ∧\n      nextColumns p W (j+6) = 2) : False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual.actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two": "theorem actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two\n    (k : Nat) (d p : Nat → Nat) (W j : Nat)\n    (hcan : Canonical (orbit 196 k) d W)\n    (hrep : ∀ i, i < W → columnSum d W i = p i)\n    (hgeom : W = 2*j+14) (hj : 14 ≤ j)\n    (hpNine : p 1 = 9)\n    (hhead : nextColumns p W 0 = 9 ∧\n      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hTail : nextColumns p W j = 4 ∧\n      (nextColumns p W (j+1) = 8 ∨ nextColumns p W (j+1) = 17) ∧\n      (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16) ∧\n      nextColumns p W (j+3) = 5 ∧\n      nextColumns p W (j+4) = 9 ∧\n      nextColumns p W (j+5) = 13 ∧\n      (nextColumns p W (j+6) = 2 ∨ nextColumns p W (j+6) = 11)) :\n    nextColumns p W (j+1) = 17 ∧\n    nextColumns p W (j+2) = 16 ∧\n    nextColumns p W (j+6) = 2",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl.six_row_growing_residual_history_control": "theorem six_row_growing_residual_history_control :\n    let s := controlRow 0\n    let r := controlRow 1\n    let q := controlRow 2\n    let a := controlRow 3\n    let b := controlRow 4\n    let p := controlRow 5\n    let T := nextColumns p 58\n    let g := nextColumns T 58\n    let e := nextColumns g 59\n    let h := nextColumns e 60\n    let k := nextColumns h 60\n    let m := nextColumns k 60\n    (∀ t, t < 12 → Canonical (controlNumber t)\n      (controlDigit t) (controlWidth t)) ∧\n    (∀ t, t < 12 → ∀ i, i < controlWidth t →\n      columnSum (controlDigit t) (controlWidth t) i = controlRow t i) ∧\n    (∀ t, t < 12 → Admissible (controlWidth t) (controlRow t)) ∧\n    (∀ t, t < 11 →\n      carry (controlRow t) (controlWidth t) = controlClock t ∧\n      nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧\n      ∀ i, i < controlWidth (t+1) →\n        nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i) ∧\n    (∀ t, t < 11 → step (controlNumber t) = controlNumber (t+1)) ∧\n    (∀ t, t < 12 → orbit (controlNumber 0) t = controlNumber t) ∧\n    (∀ t, t < 12 → controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t) ∧\n    (∀ t, t < 12 → DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧\n      ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t)) ∧\n    (∀ t, t < 11 → DecimalDigits.value (controlRow t) (controlWidth t) =\n      controlNumber (t+1)) ∧\n    (List.range 12).map controlWidth = [55, 56, 56, 57, 57, 58, 58, 59, 60, 60, 60, 60] ∧\n    (List.range 11).map controlClock = [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0] ∧\n    (List.range 12).map controlNumber =\n      [8312356002458342003554242393921323543002327432005421138, 16623601004805574007007473687853748096004765974011953276, 83859512052762314076092209566491218166052316814022585937, 157818034094623639142273429033081447233093643539044181775, 734999475029970029475017609364005819475029970029475000526, 1360000049950049950049936109827912530049950049950049999963, 5059999450549450549450288307116928929450549450549450000594, 10009999999999999999999586603233967750000000000000000000099, 109010000000000000000005363536464636349999999999999999990100, 110109999999999999999949000001099999850000000000000000001001, 210210000000000000000007999991200000799999999999999999902012, 420420000000000000000004999993400000499999999999999999914024] ∧\n    controlNumber 0 = 8312356002458342003554242393921323543002327432005421138 ∧\n    carry s 55 = 1 ∧\n    nextWidth s 55 = 56 ∧\n    (∀ i, i < 56 → nextColumns s 55 i = r i) ∧\n    carry r 56 = 0 ∧\n    nextWidth r 56 = 56 ∧\n    (∀ i, i < 56 → nextColumns r 56 i = q i) ∧\n    carry q 56 = 1 ∧\n    nextWidth q 56 = 57 ∧\n    (∀ i, i < 57 → nextColumns q 56 i = a i) ∧\n    carry a 57 = 0 ∧\n    nextWidth a 57 = 57 ∧\n    (∀ i, i < 57 → nextColumns a 57 i = b i) ∧\n    carry b 57 = 1 ∧\n    nextWidth b 57 = 58 ∧\n    (∀ i, i < 58 → nextColumns b 57 i = p i) ∧\n    carry p 58 = 0 ∧\n    nextWidth p 58 = 58 ∧\n    p 0 = 4 ∧\n    p 1 = 9 ∧\n    p 2 = 15 ∧\n    p 3 = 9 ∧\n    carry p 1 = 0 ∧\n    carry p 2 = 0 ∧\n    carry p 3 = 1 ∧\n    carry p 4 = 1 ∧\n    carry p 57 = 1 ∧\n    carry p 56 = 1 ∧\n    carry p 55 = 0 ∧\n    carry p 54 = 0 ∧\n    s 0 = 16 ∧\n    s 1 = 6 ∧\n    s 2 = 2 ∧\n    s 3 = 3 ∧\n    r 0 = 7 ∧\n    r 1 = 13 ∧\n    r 2 = 8 ∧\n    r 3 = 5 ∧\n    q 0 = 15 ∧\n    q 1 = 6 ∧\n    q 2 = 17 ∧\n    q 3 = 10 ∧\n    a 0 = 6 ∧\n    a 1 = 12 ∧\n    a 2 = 14 ∧\n    a 3 = 9 ∧\n    b 0 = 13 ∧\n    b 1 = 5 ∧\n    b 2 = 9 ∧\n    b 3 = 9 ∧\n    carry T 58 = 1 ∧\n    nextWidth T 58 = 59 ∧\n    carry g 59 = 1 ∧\n    nextWidth g 59 = 60 ∧\n    carry e 60 = 0 ∧\n    nextWidth e 60 = 60 ∧\n    carry h 60 = 0 ∧\n    nextWidth h 60 = 60 ∧\n    carry k 60 = 0 ∧\n    nextWidth k 60 = 60 ∧\n    T 0 = 9 ∧\n    T 1 = 9 ∧\n    T 2 = 10 ∧\n    (∀ i, 3 ≤ i → i < 22 → T i = 9) ∧\n    T 22 = 4 ∧\n    T 23 = 17 ∧\n    T 24 = 16 ∧\n    T 25 = 5 ∧\n    T 26 = 9 ∧\n    T 27 = 13 ∧\n    T 28 = 2 ∧\n    e 23 = 8 ∧\n    e 24 = 9 ∧\n    (∀ i, 24 ≤ i → i < 29 → e i = 9) ∧\n    e 29 = 10 ∧\n    h 29 = 1 ∧\n    k 29 = 3 ∧\n    m 29 = 7 ∧\n    (∀ i, i < 60 → m i ≤ 9) ∧\n    (∀ i, i < 58 → T i = controlRow 6 i) ∧\n    (∀ i, i < 59 → g i = controlRow 7 i) ∧\n    (∀ i, i < 60 → e i = controlRow 8 i) ∧\n    (∀ i, i < 60 → h i = controlRow 9 i) ∧\n    (∀ i, i < 60 → k i = controlRow 10 i) ∧\n    (∀ i, i < 60 → m i = controlRow 11 i) ∧\n    (14 : Nat) ≤ 22 ∧\n    (58 : Nat) = 2*29 ∧\n    (29 : Nat) = 22+7 ∧\n    (58 : Nat) = 2*22+14 ∧\n    (let X := nextWidth T 58\n     let E := nextColumns g X\n     let N := nextWidth g X\n     carry E N = 0 ∧\n       carry (nextColumns E N) N = 0 ∧\n       carry (nextColumns (nextColumns E N) N) N = 0 ∧\n       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧\n       E (22+1) = 8 ∧ E (22+2) = 9 ∧\n       (∀ i, 22+2 ≤ i → i < 29 → E i = 9) ∧ E 29 = 10)",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_cell_and_next": "theorem actual_six_cell_and_next\n    (s r q a b p : Nat → Nat) (S i : Nat)\n    (hs : Admissible S s)\n    (hr : Admissible (S+1) r) (hq : Admissible (S+1) q)\n    (ha : Admissible (S+2) a) (hb : Admissible (S+2) b)\n    (hp : Admissible (S+3) p)\n    (hsG : carry s S = 1) (hrNG : carry r (S+1) = 0)\n    (hqG : carry q (S+1) = 1) (haNG : carry a (S+2) = 0)\n    (hbG : carry b (S+2) = 1) (hpNG : carry p (S+3) = 0)\n    (hsr : ∀ k, k < S+1 → nextColumns s S k = r k)\n    (hrq : ∀ k, k < S+1 → nextColumns r (S+1) k = q k)\n    (hqa : ∀ k, k < S+2 → nextColumns q (S+1) k = a k)\n    (hab : ∀ k, k < S+2 → nextColumns a (S+2) k = b k)\n    (hbp : ∀ k, k < S+3 → nextColumns b (S+2) k = p k)\n    (hi0 : 1 ≤ i) (hi : i < S) :\n    let z := actualSix s r q a b p S i\n    let sn := carry s (S-(i+1))\n    let rn := carry r ((S+1)-(i+1))\n    let qn := carry q ((S+1)-(i+1))\n    let an := carry a ((S+2)-(i+1))\n    let bn := carry b ((S+2)-(i+1))\n    let pn := carry p ((S+3)-(i+1))\n    ValidSixCell (nextColumns p (S+3) i) z (s i) sn rn qn an bn pn ∧\n      actualSix s r q a b p S (i+1) = nextSix z (s i) sn rn qn an bn pn",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_source_centre": "theorem actual_six_source_centre\n    (s : Nat → Nat) (S i : Nat) (hs : Admissible S s)\n    (hS : S = 2*i+1) :\n    s i % 2 = 0 ∧\n      carry s (i+1) = carry s (S-i) ∧\n      carry s (S-(i+1)) = carry s i",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_later_centres": "theorem actual_six_later_centres\n    (r q a b p : Nat → Nat) (m : Nat) (hm : 1 ≤ m)\n    (hr : Admissible (2*m) r) (hq : Admissible (2*m) q)\n    (ha : Admissible (2*m+1) a) (hb : Admissible (2*m+1) b) :\n    (r m = r (m-1) ∧\n      carry r m = carry r (2*m-m) ∧\n      carry r (2*m-(m+1)) = carry r (m-1) ∧\n      carry r m = (r (m-1)+carry r (m-1))/10) ∧\n    (q m = q (m-1) ∧\n      carry q m = carry q (2*m-m) ∧\n      carry q (2*m-(m+1)) = carry q (m-1) ∧\n      carry q m = (q (m-1)+carry q (m-1))/10) ∧\n    (a m % 2 = 0 ∧\n      carry a (m+1) = carry a ((2*m+1)-m) ∧\n      carry a ((2*m+1)-(m+1)) = carry a m) ∧\n    (b m % 2 = 0 ∧\n      carry b (m+1) = carry b ((2*m+1)-m) ∧\n      carry b ((2*m+1)-(m+1)) = carry b m) ∧\n    carry p (m+1) = carry p ((2*m+2)-(m+1))"
}

APPLICATION_EXPLICIT_ARGUMENT_COUNTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes.four_predecessor_central_zero_other_than_seventeen_sixteen_impossible": 23,
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero.growing_nine_entry_other_tail_central_zero_impossible": 17,
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero.nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors": 26,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero.actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual.actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two": 13,
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl.six_row_growing_residual_history_control": 0,
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_cell_and_next": 27,
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_source_centre": 5,
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_later_centres": 11
}

APPLICATION_RESULT_TYPES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes.four_predecessor_central_zero_other_than_seventeen_sixteen_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero.growing_nine_entry_other_tail_central_zero_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero.nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero.actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible": "False",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual.actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two": "nextColumns p W (j+1) = 17 ∧\n    nextColumns p W (j+2) = 16 ∧\n    nextColumns p W (j+6) = 2",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl.six_row_growing_residual_history_control": "let s := controlRow 0\n    let r := controlRow 1\n    let q := controlRow 2\n    let a := controlRow 3\n    let b := controlRow 4\n    let p := controlRow 5\n    let T := nextColumns p 58\n    let g := nextColumns T 58\n    let e := nextColumns g 59\n    let h := nextColumns e 60\n    let k := nextColumns h 60\n    let m := nextColumns k 60\n    (∀ t, t < 12 → Canonical (controlNumber t)\n      (controlDigit t) (controlWidth t)) ∧\n    (∀ t, t < 12 → ∀ i, i < controlWidth t →\n      columnSum (controlDigit t) (controlWidth t) i = controlRow t i) ∧\n    (∀ t, t < 12 → Admissible (controlWidth t) (controlRow t)) ∧\n    (∀ t, t < 11 →\n      carry (controlRow t) (controlWidth t) = controlClock t ∧\n      nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧\n      ∀ i, i < controlWidth (t+1) →\n        nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i) ∧\n    (∀ t, t < 11 → step (controlNumber t) = controlNumber (t+1)) ∧\n    (∀ t, t < 12 → orbit (controlNumber 0) t = controlNumber t) ∧\n    (∀ t, t < 12 → controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t) ∧\n    (∀ t, t < 12 → DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧\n      ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t)) ∧\n    (∀ t, t < 11 → DecimalDigits.value (controlRow t) (controlWidth t) =\n      controlNumber (t+1)) ∧\n    (List.range 12).map controlWidth = [55, 56, 56, 57, 57, 58, 58, 59, 60, 60, 60, 60] ∧\n    (List.range 11).map controlClock = [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0] ∧\n    (List.range 12).map controlNumber =\n      [8312356002458342003554242393921323543002327432005421138, 16623601004805574007007473687853748096004765974011953276, 83859512052762314076092209566491218166052316814022585937, 157818034094623639142273429033081447233093643539044181775, 734999475029970029475017609364005819475029970029475000526, 1360000049950049950049936109827912530049950049950049999963, 5059999450549450549450288307116928929450549450549450000594, 10009999999999999999999586603233967750000000000000000000099, 109010000000000000000005363536464636349999999999999999990100, 110109999999999999999949000001099999850000000000000000001001, 210210000000000000000007999991200000799999999999999999902012, 420420000000000000000004999993400000499999999999999999914024] ∧\n    controlNumber 0 = 8312356002458342003554242393921323543002327432005421138 ∧\n    carry s 55 = 1 ∧\n    nextWidth s 55 = 56 ∧\n    (∀ i, i < 56 → nextColumns s 55 i = r i) ∧\n    carry r 56 = 0 ∧\n    nextWidth r 56 = 56 ∧\n    (∀ i, i < 56 → nextColumns r 56 i = q i) ∧\n    carry q 56 = 1 ∧\n    nextWidth q 56 = 57 ∧\n    (∀ i, i < 57 → nextColumns q 56 i = a i) ∧\n    carry a 57 = 0 ∧\n    nextWidth a 57 = 57 ∧\n    (∀ i, i < 57 → nextColumns a 57 i = b i) ∧\n    carry b 57 = 1 ∧\n    nextWidth b 57 = 58 ∧\n    (∀ i, i < 58 → nextColumns b 57 i = p i) ∧\n    carry p 58 = 0 ∧\n    nextWidth p 58 = 58 ∧\n    p 0 = 4 ∧\n    p 1 = 9 ∧\n    p 2 = 15 ∧\n    p 3 = 9 ∧\n    carry p 1 = 0 ∧\n    carry p 2 = 0 ∧\n    carry p 3 = 1 ∧\n    carry p 4 = 1 ∧\n    carry p 57 = 1 ∧\n    carry p 56 = 1 ∧\n    carry p 55 = 0 ∧\n    carry p 54 = 0 ∧\n    s 0 = 16 ∧\n    s 1 = 6 ∧\n    s 2 = 2 ∧\n    s 3 = 3 ∧\n    r 0 = 7 ∧\n    r 1 = 13 ∧\n    r 2 = 8 ∧\n    r 3 = 5 ∧\n    q 0 = 15 ∧\n    q 1 = 6 ∧\n    q 2 = 17 ∧\n    q 3 = 10 ∧\n    a 0 = 6 ∧\n    a 1 = 12 ∧\n    a 2 = 14 ∧\n    a 3 = 9 ∧\n    b 0 = 13 ∧\n    b 1 = 5 ∧\n    b 2 = 9 ∧\n    b 3 = 9 ∧\n    carry T 58 = 1 ∧\n    nextWidth T 58 = 59 ∧\n    carry g 59 = 1 ∧\n    nextWidth g 59 = 60 ∧\n    carry e 60 = 0 ∧\n    nextWidth e 60 = 60 ∧\n    carry h 60 = 0 ∧\n    nextWidth h 60 = 60 ∧\n    carry k 60 = 0 ∧\n    nextWidth k 60 = 60 ∧\n    T 0 = 9 ∧\n    T 1 = 9 ∧\n    T 2 = 10 ∧\n    (∀ i, 3 ≤ i → i < 22 → T i = 9) ∧\n    T 22 = 4 ∧\n    T 23 = 17 ∧\n    T 24 = 16 ∧\n    T 25 = 5 ∧\n    T 26 = 9 ∧\n    T 27 = 13 ∧\n    T 28 = 2 ∧\n    e 23 = 8 ∧\n    e 24 = 9 ∧\n    (∀ i, 24 ≤ i → i < 29 → e i = 9) ∧\n    e 29 = 10 ∧\n    h 29 = 1 ∧\n    k 29 = 3 ∧\n    m 29 = 7 ∧\n    (∀ i, i < 60 → m i ≤ 9) ∧\n    (∀ i, i < 58 → T i = controlRow 6 i) ∧\n    (∀ i, i < 59 → g i = controlRow 7 i) ∧\n    (∀ i, i < 60 → e i = controlRow 8 i) ∧\n    (∀ i, i < 60 → h i = controlRow 9 i) ∧\n    (∀ i, i < 60 → k i = controlRow 10 i) ∧\n    (∀ i, i < 60 → m i = controlRow 11 i) ∧\n    (14 : Nat) ≤ 22 ∧\n    (58 : Nat) = 2*29 ∧\n    (29 : Nat) = 22+7 ∧\n    (58 : Nat) = 2*22+14 ∧\n    (let X := nextWidth T 58\n     let E := nextColumns g X\n     let N := nextWidth g X\n     carry E N = 0 ∧\n       carry (nextColumns E N) N = 0 ∧\n       carry (nextColumns (nextColumns E N) N) N = 0 ∧\n       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧\n       E (22+1) = 8 ∧ E (22+2) = 9 ∧\n       (∀ i, 22+2 ≤ i → i < 29 → E i = 9) ∧ E 29 = 10)",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_cell_and_next": "let z := actualSix s r q a b p S i\n    let sn := carry s (S-(i+1))\n    let rn := carry r ((S+1)-(i+1))\n    let qn := carry q ((S+1)-(i+1))\n    let an := carry a ((S+2)-(i+1))\n    let bn := carry b ((S+2)-(i+1))\n    let pn := carry p ((S+3)-(i+1))\n    ValidSixCell (nextColumns p (S+3) i) z (s i) sn rn qn an bn pn ∧\n      actualSix s r q a b p S (i+1) = nextSix z (s i) sn rn qn an bn pn",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_source_centre": "s i % 2 = 0 ∧\n      carry s (i+1) = carry s (S-i) ∧\n      carry s (S-(i+1)) = carry s i",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_later_centres": "(r m = r (m-1) ∧\n      carry r m = carry r (2*m-m) ∧\n      carry r (2*m-(m+1)) = carry r (m-1) ∧\n      carry r m = (r (m-1)+carry r (m-1))/10) ∧\n    (q m = q (m-1) ∧\n      carry q m = carry q (2*m-m) ∧\n      carry q (2*m-(m+1)) = carry q (m-1) ∧\n      carry q m = (q (m-1)+carry q (m-1))/10) ∧\n    (a m % 2 = 0 ∧\n      carry a (m+1) = carry a ((2*m+1)-m) ∧\n      carry a ((2*m+1)-(m+1)) = carry a m) ∧\n    (b m % 2 = 0 ∧\n      carry b (m+1) = carry b ((2*m+1)-m) ∧\n      carry b ((2*m+1)-(m+1)) = carry b m) ∧\n    carry p (m+1) = carry p ((2*m+2)-(m+1))"
}

APPLICATION_ACCEPTED_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne"
]

APPLICATION_ACCEPTED_KEYS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "10b6f0028a4648d066f61bc5308c18827e92a53ec270eaa835b54d9ceba71f77",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "59439aa6b447f57608f823aa1f5a0b9ac84fe0e7f7f5e0590eced82a54644c94",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "efd2cfd85986f25107a381ffb0a2aa086bc6167758690b21d55a8fd03a470f76",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "082d2e0b6f94cd5733f723217e787a074fb97791dc5d812609c716a2c94bf807",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "b185f009948a29984fdec0ca3832a9b8ab74a814bb9274e250dd4cfc0dc16de9",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "ace33483e3ab52aea958df7a1f64782c98ada5be18d07fb2617d3997d32e4878",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "00fb8c4eddaeb8dbc10c753872cd136f077bbf89b7a0b082f520f986bddff2c6",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "9ad23284aeb949d4323a0b99e1afeb2865460ec5814e6e70b1674a46f1a9eb0d",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "c607594ebd3dbf4ca6086403edce880895b14ca373bde9f1c25b83c7c356e58b",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "a846878ba5113a8ffe86752dc5c4b3731c0d7dc187baf324043f960aa25a587b",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "d135a3960f7e1d8f828ac7c04f750d395b3fac3691de9722e9a7183e6d7fdf6c",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "8946635bf3e636fbff62dc9581c58eaf5d3e11f4b1b98bd87815e185c4932211",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "727b2379ff324e08754be51a7a2808d58d82113dbe0555f11e9e1e3e50c50465",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "529d65960b63336ea6b183d2aa2c8668ed345ef196a5435d86be07b749b5826a",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "611d95c10152f9279fd019af879f07fbf376c27382b88a1f500f2de6e2a14f33",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "da0d0229700c88d302ab0f9aabe2b5522eefcbaa266393cc5cd8afc884b919ef",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "a83b26bc208291678ffde1da4a87d5949450acbd7ec4d45e10b2688b182b3c6d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "5f3eb50db5080dae265edb91dafb23bfd3608f2bae983068c1493182003a4843",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "a8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "90306b4d5992d9857a7db62926f3ce1ddb3e8a48eb4890fd352d294113b229a4",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "29426d9db6e6195a20e25088846ff529ab72351ab4b058ef61e3737d3b8cfa1b",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "d62fb75db517eae0849e4791d4c88fa4b3c5bcf3e2a89a1894d1ee3a63404114",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "6dafac5215ced0c3c3ef06ea6967eec93e0ab445ca8d85cbbe3795a3ed034ab6",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "e9135fa7fec0fd142de6e0d6e69c2e81d93f52c7d19956d6efe67a0695d1a738",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "b79236949ca0e867bc0541c1c0d5a3c54493ed9d46ab04cdf8b0a90ba100031d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "545e929e83a1a7d3cefb01571671e2842123c1653f41217b02f66a3b16d27327",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "eb940bbdc5071b345fad51262641b1d65a8078c5a3a0cc57a84f96d8f6e274d2",
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "e1417daad26e0d0a8cc14ff77fcdf365bc9e4fad0ea380ae39f56f5901c17761",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "a42d739924b02fe465f4417efa21d9da56534ef2e1dee997631424c32f09e690",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "1de77c548fbcde7aba653fa94894a1266eec4062fcb777ef1521203d31fb685f",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "1f4b5e1da71f746e38699267c3ce38185a149284e976dec8fc2a401967e0444f"
}

APPLICATION_ACCEPTED_SOURCE_BLOBS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "7dc6968db72710efce361513510b972d366f8537",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "23ed44734c21f96d0a3ebb1c8d9878bdc8536dcf",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "b72e51b71daeb40f7cb6c7ef919a6f31a1f04c99",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "6926d9a0a563d3d69a6952f218630cbed41a0456",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "76ea90f39386625e12bb06852308315df4fed6c1",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "bc77d04006e03060f8fab059d34d42fcdcacf78b",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "1e03ee21a779074500e8306462c797a8c8b69c81",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "754e448f22b261eb984f7fae7e93ad15d84a8da3",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "842e06c07f5cc7ab421318c9d1d9e0e19f90a07f",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "26ea0f690a6d8875499922414fc7e2f3cbdfa939",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "c8d49502c88190a2303c140be6ecf1bf260d715d",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "1a5c1941a5313f44ba449c4189edd970e1e39b74",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "dd5e29f4d1990b5d8ab8db8555d1c719c19dd2a6",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "f5227207442af11eecd6af5382d06e75acb740b6",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "4713bdc0e9426c9aa9152440eb83decdb8c36d95",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "be2c8f0ab9e5c1969882fe4f3014ea721692a2b1",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "25fafd5194feab2ba6af379010c430c5c16188fd",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "ae5215f52d6f0a627a90ac389535ab6a7ce1c153",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "970f2f72e96457515e2d6f8c523ceb6bea0bfb91",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "140e9db93731752fe16959f1a5ca459cdcd79bbf",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "fd6585b4cca752f7d516b1664fc6fb826897698c",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "634177db8203ee8a4c7de510bac45a0fd01c1997",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "32ed386168aab7dff3e6ef83125b60d881bb85f1",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "1ae287bc7095104803c809d8bd4635ccf75edb30",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "ca50c609bc08b18f7df88c656c1371625cbfe1ba",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "1b3e147fb60beddef88754bbf02179536955214d",
    "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "ef336c593b8838b6b6f2c1cd1254eaa4f1c3961c",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "8b8f7aab65188f2d2f9f4bc5cba802f94c1ce1a7",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "5eb75bbe2670f295cb76794dee91ab509b3e4e88",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "3da920a74627dddd9c48a0da5df4b247200c4ca3"
}

APPLICATION_ACCEPTED_IMPORTS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": [
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": [
        "P196.Foundations.LychrelDigitSums"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": [
        "P196.Foundations.LychrelDigitSums",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit"
    ],
    "P196.Foundations.LychrelDigitSums": [
        "Std"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": [
        "Lean",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": [
        "Lean",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": [
        "Lean",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne"
    ],
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne"
    ]
}

APPLICATION_IMPORTED_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne"
]

APPLICATION_MODULE_DONORS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "history",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "uniform",
    "P196.Foundations.LychrelDigitSums": "uniform",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "centralone",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "centralone",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "centralone",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "centralone"
}

APPLICATION_ACCEPTANCE_AUTHORITIES = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": {
        "donor": "history",
        "path": "serotine90-actual-nine-prefix-four-history-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": {
        "donor": "history",
        "path": "serotine90-actual-nine-prefix-four-history-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": {
        "donor": "history",
        "path": "original/numeric/original/twelve/serotine90-eighteen-zero-nine-nine-ancestry-exclusion-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": {
        "donor": "history",
        "path": "original/numeric/serotine90-eighteen-zero-nine-nine-numeric-exclusion-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": {
        "donor": "history",
        "path": "original/numeric/original/twelve/serotine90-eighteen-zero-nine-nine-ancestry-exclusion-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": {
        "donor": "uniform",
        "path": "original/bc77/serotine90-nine-fifteen-growing-four-eight-seven-five-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/serotine90-nine-fifteen-minimum-gap-history-control-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": {
        "donor": "uniform",
        "path": "serotine90-nine-fifteen-uniform-four-ancestor-eleven-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": {
        "donor": "uniform",
        "path": "serotine90-nine-fifteen-uniform-four-ancestor-eleven-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/serotine90-nongrowth-predecessor-history-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": {
        "donor": "history",
        "path": "original/numeric/original/twelve/original/entry/serotine90-predecessor-entry-parity-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": {
        "donor": "history",
        "path": "original/prefix98/original/precursor/original/obstruction/original/control/serotine90-seven-eight-even-boundary-control-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": {
        "donor": "history",
        "path": "original/prefix98/original/precursor/original/obstruction/serotine90-seven-eight-even-boundary-growth-obstruction-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": {
        "donor": "history",
        "path": "original/prefix98/original/precursor/serotine90-seven-eight-growth-predecessor-structure-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": {
        "donor": "history",
        "path": "original/prefix98/serotine90-seven-eight-growth-prefix-structure-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": {
        "donor": "history",
        "path": "original/numeric/original/twelve/original/entry/serotine90-predecessor-entry-parity-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": {
        "donor": "history",
        "path": "original/numeric/original/twelve/original/ten/serotine90-ten-one-eighteen-exclusion-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": {
        "donor": "history",
        "path": "original/numeric/original/twelve/original/odd_even/serotine90-odd-even-ancestry-exclusions-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": {
        "donor": "history",
        "path": "original/numeric/original/twelve/original/odd_even/serotine90-odd-even-ancestry-exclusions-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": {
        "donor": "history",
        "path": "original/ng333/serotine90-nongrowth-predecessor-history-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/serotine90-two-seven-seven-seven-exit-continuation-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/serotine90-two-seven-seven-seven-profiles-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/serotine90-two-seven-seven-seven-zero-marker-control-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/serotine90-two-seven-seven-seven-nine-continuation-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/serotine90-two-seven-seven-seven-sixth-continuation-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/serotine90-two-seven-seven-seven-zero-marker-control-verification.json"
    },
    "P196.Foundations.LychrelDigitSums": {
        "donor": "uniform",
        "path": "original/bc77/original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/original/growth/original/neighbour/original/own/original/92af-active-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": {
        "donor": "centralone",
        "path": "serotine90-nine-fifteen-central-one-ancestry-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": {
        "donor": "centralone",
        "path": "serotine90-nine-fifteen-central-one-ancestry-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": {
        "donor": "centralone",
        "path": "serotine90-nine-fifteen-central-one-ancestry-verification.json"
    },
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": {
        "donor": "centralone",
        "path": "serotine90-nine-fifteen-central-one-ancestry-verification.json"
    }
}

APPLICATION_OWNER_PINS = {
    "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
    "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "a2e9398038bba19ef7375bd7af6b6b0fa4bb95c8",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "6a63580989c876239ffc14977e2a713f3687dd70",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "17f9586d020b76ba4891b03f3213e55728e55a18",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "30ea821efdbfef9cfe24d5a42b4e1580917104f0",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenZeroMarkerControl.json": "ce0197a4db03c7713d4f57b35626f7b2adbc325f",
    "lean/registry.d/Actual196ZeroGapNineFifteenMinimumGapHistoryControl.json": "397aa5d3e4238e9776eff9e8891d03d30ff839d4",
    "lean/registry.d/Actual196ZeroGapPredecessorEntryParity.json": "c824bdc87528b85216fa2a11e5f6d2e975b07974",
    "lean/registry.d/Actual196ZeroGapTenOneEighteenExclusion.json": "935f5d333a6d3e6301619ff02b2f913916dbea08",
    "lean/registry.d/Actual196ZeroGapOddEvenAncestryExclusions.json": "0200d403a4ec4da59829fe121df1ebe79f0df1f2",
    "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineAncestryExclusion.json": "70407cd7a0d5756357865864e9912554d150bf39",
    "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryControl.json": "6d3e33767879b82f668d8a289e7421e581564119",
    "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryGrowthObstruction.json": "447307a614f63a42bec07e6ec89e613f53cc1f88",
    "lean/registry.d/Actual196ZeroGapSevenEightGrowthPredecessorStructure.json": "685d669195a877d2e1369327cc5bb94c6dc9ec2c",
    "lean/registry.d/Actual196ZeroGapSevenEightGrowthPrefixStructure.json": "242abf747bde90e503044a6aff8e41bfa45a9bf8",
    "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineNumericExclusion.json": "193aa54abd7495f143f5fc14bc127dd77643803a",
    "lean/registry.d/Actual196ZeroGapNineFifteenGrowingFourEightSevenFive.json": "dd1ca35d1cb9bd2aa7de59b9fef42cad30f0b6b0",
    "lean/registry.d/Actual196ZeroGapActualNinePrefixFourHistory.json": "f2722d49a4da0135f9411bb7cc365704c955d8ad",
    "lean/registry.d/Actual196ZeroGapNineFifteenUniformFourAncestorEleven.json": "2c905e698f7c5355d2ed6a0cbd35f01c8e2985e7",
    "lean/registry.d/Actual196ZeroGapNineFifteenCentralOneAncestry.json": "525e8fc1362b37e1f3a5053045ca6b52ea554c41"
}

APPLICATION_OWNER_DONORS = {
    "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "uniform",
    "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "uniform",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "uniform",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "uniform",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "uniform",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "uniform",
    "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenZeroMarkerControl.json": "uniform",
    "lean/registry.d/Actual196ZeroGapNineFifteenMinimumGapHistoryControl.json": "uniform",
    "lean/registry.d/Actual196ZeroGapPredecessorEntryParity.json": "history",
    "lean/registry.d/Actual196ZeroGapTenOneEighteenExclusion.json": "history",
    "lean/registry.d/Actual196ZeroGapOddEvenAncestryExclusions.json": "history",
    "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineAncestryExclusion.json": "history",
    "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryControl.json": "history",
    "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryGrowthObstruction.json": "history",
    "lean/registry.d/Actual196ZeroGapSevenEightGrowthPredecessorStructure.json": "history",
    "lean/registry.d/Actual196ZeroGapSevenEightGrowthPrefixStructure.json": "history",
    "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineNumericExclusion.json": "history",
    "lean/registry.d/Actual196ZeroGapNineFifteenGrowingFourEightSevenFive.json": "uniform",
    "lean/registry.d/Actual196ZeroGapActualNinePrefixFourHistory.json": "history",
    "lean/registry.d/Actual196ZeroGapNineFifteenUniformFourAncestorEleven.json": "uniform",
    "lean/registry.d/Actual196ZeroGapNineFifteenCentralOneAncestry.json": "centralone"
}

APPLICATION_SUPPORT_FILES = {}

APPLICATION_KNOWN_ABSENT_KEYS = {
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
}

APPLICATION_SHARED_MODULES = [
    "P196.Foundations.LychrelDigitSums",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
]

APPLICATION_IMPORTED_KEYS = {
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "10b6f0028a4648d066f61bc5308c18827e92a53ec270eaa835b54d9ceba71f77",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "59439aa6b447f57608f823aa1f5a0b9ac84fe0e7f7f5e0590eced82a54644c94",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "efd2cfd85986f25107a381ffb0a2aa086bc6167758690b21d55a8fd03a470f76",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "082d2e0b6f94cd5733f723217e787a074fb97791dc5d812609c716a2c94bf807",
    "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "b185f009948a29984fdec0ca3832a9b8ab74a814bb9274e250dd4cfc0dc16de9",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "ace33483e3ab52aea958df7a1f64782c98ada5be18d07fb2617d3997d32e4878",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "00fb8c4eddaeb8dbc10c753872cd136f077bbf89b7a0b082f520f986bddff2c6",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "9ad23284aeb949d4323a0b99e1afeb2865460ec5814e6e70b1674a46f1a9eb0d",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "c607594ebd3dbf4ca6086403edce880895b14ca373bde9f1c25b83c7c356e58b",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "a846878ba5113a8ffe86752dc5c4b3731c0d7dc187baf324043f960aa25a587b",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "d135a3960f7e1d8f828ac7c04f750d395b3fac3691de9722e9a7183e6d7fdf6c",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "8946635bf3e636fbff62dc9581c58eaf5d3e11f4b1b98bd87815e185c4932211",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "727b2379ff324e08754be51a7a2808d58d82113dbe0555f11e9e1e3e50c50465",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "529d65960b63336ea6b183d2aa2c8668ed345ef196a5435d86be07b749b5826a",
    "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "611d95c10152f9279fd019af879f07fbf376c27382b88a1f500f2de6e2a14f33",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "da0d0229700c88d302ab0f9aabe2b5522eefcbaa266393cc5cd8afc884b919ef",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "a83b26bc208291678ffde1da4a87d5949450acbd7ec4d45e10b2688b182b3c6d",
    "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "5f3eb50db5080dae265edb91dafb23bfd3608f2bae983068c1493182003a4843",
    "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "a8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237",
    "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "1de77c548fbcde7aba653fa94894a1266eec4062fcb777ef1521203d31fb685f",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "a42d739924b02fe465f4417efa21d9da56534ef2e1dee997631424c32f09e690",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "1f4b5e1da71f746e38699267c3ce38185a149284e976dec8fc2a401967e0444f",
    "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "e1417daad26e0d0a8cc14ff77fcdf365bc9e4fad0ea380ae39f56f5901c17761"
}

APPLICATION_PROVENANCE_ONLY_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
    "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
    "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
    "P196.Foundations.IncomingCarry",
]

APPLICATION_AUTHORITY_HELPERS = {
    "uniform": {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/uniform_authority.py",
        "git_blob": "d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb"
    },
    "history": {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/history_authority.py",
        "git_blob": "de57acd31876a8848f430c828fb913920aa6f504"
    },
    "prefix": {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/prefix_authority.py",
        "git_blob": "29669c967b10018b902b630efaf36e2d460505d7"
    },
    "pending": {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/prepare_pending_core.py",
        "git_blob": "f0fb369888482bba759cefe47fd62e77902c6ce4"
    },
    "pending_authority": {
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/pending_original_authority.py",
        "git_blob": "334519f1f7d59aa3a6d62e01468044d39176100d"
    }
}

APPLICATION_RETAINED_NOT_IMPORTED_MODULES = [
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
    "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction"
]

APPLICATION_IMPORTED_AUDIT_INPUTS = [
    {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes",
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/imported_audits/ZeroGapNineFifteenCentralZeroOtherSuffixes.lean.txt",
        "git_blob": "93249929dd96542f8054272b25df9a7f8dad47f1",
        "endpoints": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenCentralZeroOtherSuffixes.four_predecessor_central_zero_other_than_seventeen_sixteen_impossible"
        ],
        "explicit_arguments": [
            23
        ]
    },
    {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero",
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/imported_audits/ZeroGapNineFifteenGrowingOtherCentralZero.lean.txt",
        "git_blob": "4d815b7217230ad3ee75ffd4bbde989cd1b73d9b",
        "endpoints": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingOtherCentralZero.growing_nine_entry_other_tail_central_zero_impossible"
        ],
        "explicit_arguments": [
            17
        ]
    },
    {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero",
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/imported_audits/ZeroGapNineFifteenUniformAncestryCentralZero.lean.txt",
        "git_blob": "e02e2ef674a953740dd3418434355f30b9c33f1d",
        "endpoints": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralZero.nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_has_no_four_predecessors"
        ],
        "explicit_arguments": [
            26
        ]
    },
    {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero",
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/imported_audits/ZeroGapActualNineFifteenUniformAncestryCentralZero.lean.txt",
        "git_blob": "2356618e6b93a7c293947fae1b95ada03d84b85b",
        "endpoints": [
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralZero.actual196_nine_branch_minimum_gap_central_zero_other_than_seventeen_sixteen_impossible"
        ],
        "explicit_arguments": [
            13
        ]
    },
    {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual",
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/imported_audits/ZeroGapActualNineFifteenUniformAncestryResidual.lean.txt",
        "git_blob": "1e46255cfe8aad37081676f75f0431810c9a62d0",
        "endpoints": [
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryResidual.actual196_nine_branch_minimum_gap_tail_is_seventeen_sixteen_two"
        ],
        "explicit_arguments": [
            13
        ]
    },
    {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl",
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/imported_audits/ZeroGapNineFifteenSixRowGrowingControl.lean.txt",
        "git_blob": "e8e3318abc99f743a6f06f745634ecc8692bf491",
        "endpoints": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl.six_row_growing_residual_history_control"
        ],
        "explicit_arguments": [
            0
        ]
    },
    {
        "module": "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry",
        "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls/imported_audits/ZeroGapNineFifteenSixRowGrowthGeometry.lean.txt",
        "git_blob": "93ff7bbe3c230a719b17f6976f7164c3e29a1e34",
        "endpoints": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_cell_and_next",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_source_centre",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowthGeometry.actual_six_later_centres"
        ],
        "explicit_arguments": [
            27,
            5,
            11
        ]
    }
]

PRODUCER_TAGS = [
    "uniform",
    "history",
    "centralone"
]

PRODUCERS = {
    "uniform": {
        "metadata": {
            "tag": "uniform",
            "id": 17871324896,
            "name": "serotine90-nine-fifteen-uniform-four-ancestor-eleven-evidence-51845089764-1",
            "sha256": "ac07141dc27c96f2b1e24c277f5009d10f4b850f7937bba8b0eac9298bfa3695",
            "zip_bytes": 281887753,
            "source_commit": "79bcf4aa7311796d3f511e4c3bf65b8475acb172",
            "source_tree": "b59c1ce92fdee7efbf9e0789062d9e446ef53a00",
            "base_commit": "13a20b64f0b47fc579601a47602e360186a381dc",
            "run_id": 51845089764,
            "job_id": 160284579891,
            "run_attempt": 1,
            "binding_count": 3504,
            "binding_pin": {
                "bytes": 1170087,
                "sha256": "b667b88e27328f0090b67e73ad8e46a495e093b5d08b833de1b758f88461a28f",
            },
            "report_pin": {
                "bytes": 819053,
                "sha256": "725cab20ec25759c39284d6951c654566aee8c4bba99edcfaa3b29ffa9b7962b",
            },
            "acceptance_pin": {
                "bytes": 53289,
                "sha256": "916cac3808bf6e2a2863df03aa7dce1d93f0d91ec0c562330ad99223f4bc7c27",
            },
            "ledger_pin": {
                "bytes": 5937,
                "sha256": "d33097691ace1074acfd4f6b20334ea5c935278bea0028955db4af65d4d722ec",
            },
            "expected_fresh_modules": 2,
            "expected_fresh_replays": 2,
            "expected_audited_endpoints": 2,
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "754e448f22b261eb984f7fae7e93ad15d84a8da3",
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "842e06c07f5cc7ab421318c9d1d9e0e19f90a07f",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "9ad23284aeb949d4323a0b99e1afeb2865460ec5814e6e70b1674a46f1a9eb0d",
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "c607594ebd3dbf4ca6086403edce880895b14ca373bde9f1c25b83c7c356e58b",
            },
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "842e06c07f5cc7ab421318c9d1d9e0e19f90a07f",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "754e448f22b261eb984f7fae7e93ad15d84a8da3",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "9ad23284aeb949d4323a0b99e1afeb2865460ec5814e6e70b1674a46f1a9eb0d",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "c607594ebd3dbf4ca6086403edce880895b14ca373bde9f1c25b83c7c356e58b",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven",
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven.four_predecessor_minimum_gap_eleven_impossible",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven.nine_branch_minimum_gap_eleven_has_no_four_predecessors",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven.four_predecessor_minimum_gap_eleven_impossible",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven.nine_branch_minimum_gap_eleven_has_no_four_predecessors",
        ],
        "project": "Actual196ZeroGapNineFifteenUniformFourAncestorEleven",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven",
        "runtime": "serotine90-nine-fifteen-uniform-four-ancestor-eleven",
        "workflow": ".github/workflows/research-serotine90-nine-fifteen-uniform-four-ancestor-eleven.yml",
        "success": "EXACT_ACCEPTED_NINE_FIFTEEN_UNIFORM_FOUR_ANCESTOR_ELEVEN_INPUTS_READY",
        "report": "serotine90-nine-fifteen-uniform-four-ancestor-eleven-verification.json",
        "acceptance": "serotine90-nine-fifteen-uniform-four-ancestor-eleven-acceptance.json",
        "intake": "serotine90-nine-fifteen-uniform-four-ancestor-eleven-intake.json",
        "log": "serotine90-nine-fifteen-uniform-four-ancestor-eleven-verification.log",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/restore_inputs.py": "d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb",
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/candidate-inputs.json": "b7e229106dda9bfc6a49b20451874f8af0a214d3",
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/preflight.py": "b9eb71cba7cd437a935633d370712d933543e12f",
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/check_result.py": "1a95537d46f00f34745de7a6de6bf64aa285e809",
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/collect_evidence.py": "519d5d649e83980663bd9df9b7e51a946c7643bb",
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/workflow.yml": "342972900789fafa51bf298f82cc0a36f42190cc",
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/registry.json": "2c905e698f7c5355d2ed6a0cbd35f01c8e2985e7",
        },
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/ZeroGapNineFifteenUniformFourAncestorEleven.lean.txt",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/ZeroGapNineFifteenUniformAncestryEleven.lean.txt",
        },
        "old_modules": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive",
        ],
        "old_keys": {
            "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "6dafac5215ced0c3c3ef06ea6967eec93e0ab445ca8d85cbbe3795a3ed034ab6",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "b79236949ca0e867bc0541c1c0d5a3c54493ed9d46ab04cdf8b0a90ba100031d",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "545e929e83a1a7d3cefb01571671e2842123c1653f41217b02f66a3b16d27327",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "d62fb75db517eae0849e4791d4c88fa4b3c5bcf3e2a89a1894d1ee3a63404114",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "29426d9db6e6195a20e25088846ff529ab72351ab4b058ef61e3737d3b8cfa1b",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "90306b4d5992d9857a7db62926f3ce1ddb3e8a48eb4890fd352d294113b229a4",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "e9135fa7fec0fd142de6e0d6e69c2e81d93f52c7d19956d6efe67a0695d1a738",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "eb940bbdc5071b345fad51262641b1d65a8078c5a3a0cc57a84f96d8f6e274d2",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "00fb8c4eddaeb8dbc10c753872cd136f077bbf89b7a0b082f520f986bddff2c6",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "ace33483e3ab52aea958df7a1f64782c98ada5be18d07fb2617d3997d32e4878",
        },
        "old_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": "bc77d04006e03060f8fab059d34d42fcdcacf78b",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": "1e03ee21a779074500e8306462c797a8c8b69c81",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": "970f2f72e96457515e2d6f8c523ceb6bea0bfb91",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": "140e9db93731752fe16959f1a5ca459cdcd79bbf",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": "fd6585b4cca752f7d516b1664fc6fb826897698c",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": "634177db8203ee8a4c7de510bac45a0fd01c1997",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": "32ed386168aab7dff3e6ef83125b60d881bb85f1",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": "1ae287bc7095104803c809d8bd4635ccf75edb30",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": "ca50c609bc08b18f7df88c656c1371625cbfe1ba",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": "1b3e147fb60beddef88754bbf02179536955214d",
            "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
        },
        "old_imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation": [
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction": [
                "P196.Foundations.LychrelDigitSums",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
                "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
            ],
            "P196.Foundations.LychrelDigitSums": [
                "Std",
            ],
        },
        "old_owner_pins": {
            "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
            "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "a2e9398038bba19ef7375bd7af6b6b0fa4bb95c8",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "6a63580989c876239ffc14977e2a713f3687dd70",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "17f9586d020b76ba4891b03f3213e55728e55a18",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "30ea821efdbfef9cfe24d5a42b4e1580917104f0",
            "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenZeroMarkerControl.json": "ce0197a4db03c7713d4f57b35626f7b2adbc325f",
            "lean/registry.d/Actual196ZeroGapNineFifteenMinimumGapHistoryControl.json": "397aa5d3e4238e9776eff9e8891d03d30ff839d4",
            "lean/registry.d/Actual196ZeroGapNineFifteenGrowingFourEightSevenFive.json": "dd1ca35d1cb9bd2aa7de59b9fef42cad30f0b6b0",
        },
        "old_provenance": [
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical",
            "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
            "P196.Foundations.IncomingCarry",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
        ],
        "old_imported_modules": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive",
        ],
        "nested_tag": "bc77",
        "old_absent": [
            "P196.Foundations.LychrelDigitSums",
        ],
        "additional_fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/prepare_pending_core.py": "f0fb369888482bba759cefe47fd62e77902c6ce4",
            "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-uniform-four-ancestor-eleven/pending_original_authority.py": "334519f1f7d59aa3a6d62e01468044d39176100d",
            ".github/workflows/research-serotine90-nine-fifteen-uniform-four-ancestor-eleven.yml": "342972900789fafa51bf298f82cc0a36f42190cc",
            "lean/registry.d/Actual196ZeroGapNineFifteenUniformFourAncestorEleven.json": "2c905e698f7c5355d2ed6a0cbd35f01c8e2985e7",
        },
        "public_types": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven.four_predecessor_minimum_gap_eleven_impossible": "theorem four_predecessor_minimum_gap_eleven_impossible\n    (q a b p : Nat → Nat) (L j : Nat)\n    (hq : Admissible L q) (ha : Admissible (L+1) a)\n    (hb : Admissible (L+1) b) (hp : Admissible (L+1) p)\n    (hgeom : L+1 = 2*j+14) (hj : 14 ≤ j)\n    (hqG : carry q L = 1)\n    (haNG : carry a (L+1) = 0) (hbNG : carry b (L+1) = 0)\n    (hpNG : carry p (L+1) = 0)\n    (hqa : ∀ i, i < L+1 → nextColumns q L i = a i)\n    (hab : ∀ i, i < L+1 → nextColumns a (L+1) i = b i)\n    (hbp : ∀ i, i < L+1 → nextColumns b (L+1) i = p i)\n    (hpNine : p 1 = 9)\n    (hhead : nextColumns p (L+1) 0 = 9 ∧\n      nextColumns p (L+1) 1 = 9 ∧ nextColumns p (L+1) 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p (L+1) i = 9)\n    (hTail : nextColumns p (L+1) j = 4 ∧\n      nextColumns p (L+1) (j+1) = 8 ∧\n      nextColumns p (L+1) (j+2) = 7 ∧\n      nextColumns p (L+1) (j+3) = 5 ∧\n      nextColumns p (L+1) (j+4) = 9 ∧\n      nextColumns p (L+1) (j+5) = 13 ∧\n      nextColumns p (L+1) (j+6) = 11) : False",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven.nine_branch_minimum_gap_eleven_has_no_four_predecessors": "theorem nine_branch_minimum_gap_eleven_has_no_four_predecessors\n    (q a b p : Nat → Nat) (Q A B W j : Nat)\n    (hq : Admissible Q q) (ha : Admissible A a)\n    (hb : Admissible B b) (hp : Admissible W p)\n    (hwQA : nextWidth q Q = A)\n    (hwAB : nextWidth a A = B)\n    (hwBP : nextWidth b B = W)\n    (hqa : ∀ i, i < A → nextColumns q Q i = a i)\n    (hab : ∀ i, i < B → nextColumns a A i = b i)\n    (hbp : ∀ i, i < W → nextColumns b B i = p i)\n    (hgeom : W = 2*j+14) (hj : 14 ≤ j)\n    (hpNG : carry p W = 0) (hpNine : p 1 = 9)\n    (hhead : nextColumns p W 0 = 9 ∧\n      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hTail : nextColumns p W j = 4 ∧\n      nextColumns p W (j+1) = 8 ∧\n      nextColumns p W (j+2) = 7 ∧\n      nextColumns p W (j+3) = 5 ∧\n      nextColumns p W (j+4) = 9 ∧\n      nextColumns p W (j+5) = 13 ∧\n      nextColumns p W (j+6) = 11) : False",
        },
        "argument_counts": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven.four_predecessor_minimum_gap_eleven_impossible": 23,
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven.nine_branch_minimum_gap_eleven_has_no_four_predecessors": 26,
        },
        "result_types": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven.four_predecessor_minimum_gap_eleven_impossible": "False",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven.nine_branch_minimum_gap_eleven_has_no_four_predecessors": "False",
        },
        "raw_receipt_pins": {
            "artifact-bindings.json": {
                "bytes": 1170087,
                "sha256": "b667b88e27328f0090b67e73ad8e46a495e093b5d08b833de1b758f88461a28f",
            },
            "serotine90-nine-fifteen-uniform-four-ancestor-eleven-verification.json": {
                "bytes": 819053,
                "sha256": "725cab20ec25759c39284d6951c654566aee8c4bba99edcfaa3b29ffa9b7962b",
            },
            "serotine90-nine-fifteen-uniform-four-ancestor-eleven-acceptance.json": {
                "bytes": 53289,
                "sha256": "916cac3808bf6e2a2863df03aa7dce1d93f0d91ec0c562330ad99223f4bc7c27",
            },
            "serotine90-nine-fifteen-uniform-four-ancestor-eleven-intake.json": {
                "bytes": 660811,
                "sha256": "a44f2e7a23d111ff2e43f46e2bd47bd7b6d5a7ec0c354c2a3955023d1de21e03",
            },
            "lean/.lake/kernel-replay-ok.json": {
                "bytes": 5937,
                "sha256": "d33097691ace1074acfd4f6b20334ea5c935278bea0028955db4af65d4d722ec",
            },
            "serotine90-nine-fifteen-uniform-four-ancestor-eleven-pending-core-prepare.json": {
                "bytes": 1036919,
                "sha256": "9246ba4b2f0a0a1982ebe202e008aabbd7a3df4a973e1704146236e1d5514d1e",
            },
            "serotine90-nine-fifteen-uniform-four-ancestor-eleven-pending-core-admit.json": {
                "bytes": 11771,
                "sha256": "42de9cc864be4d1ca442123abc85292374fbb03f05fd33b7b1a7e79907d3e3e1",
            },
        },
    },
    "history": {
        "metadata": {
            "tag": "history",
            "id": 17850688440,
            "name": "serotine90-actual-nine-prefix-four-history-evidence-51792252625-1",
            "sha256": "0637752c73661f8322af54ae2ae1f6ccd915e357e7dd45bb285e2b1547bae569",
            "zip_bytes": 364925507,
            "source_commit": "e55da4017d9a9c578b2d8c28f42b0dea75747362",
            "source_tree": "5d0a44759bbb51ddf98e2c589a4d07102474fe8f",
            "base_commit": "4e1f2b2bf53fc1d6922e1a23d61520464ffe0d0a",
            "run_id": 51792252625,
            "job_id": 160116095478,
            "run_attempt": 1,
            "binding_count": 4011,
            "binding_pin": {
                "bytes": 1123426,
                "sha256": "c47cb591a68bccf177686af9e6da45c0553d30426f8d4642382ca3129ff7ee9a",
            },
            "report_pin": {
                "bytes": 815007,
                "sha256": "f8014b43043476d6adc998499ffa5386ab1141d4650cc9dc907bcd35d282a5d0",
            },
            "acceptance_pin": {
                "bytes": 103694,
                "sha256": "f5b66bd0f18c11ee17a6aa5d33f50ed924ee9cc0daacbbcadc54361054330394",
            },
            "ledger_pin": {
                "bytes": 3888,
                "sha256": "92adc5c76660b5154112d86e3d3da3f17f4a9e2481f25ed9c3d00a2ca544a73b",
            },
            "expected_fresh_modules": 2,
            "expected_fresh_replays": 2,
            "expected_audited_endpoints": 2,
            "source_git_blobs": {
                "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "23ed44734c21f96d0a3ebb1c8d9878bdc8536dcf",
                "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "7dc6968db72710efce361513510b972d366f8537",
            },
            "accepted_replay_keys": {
                "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "10b6f0028a4648d066f61bc5308c18827e92a53ec270eaa835b54d9ceba71f77",
                "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "59439aa6b447f57608f823aa1f5a0b9ac84fe0e7f7f5e0590eced82a54644c94",
            },
        },
        "modules": [
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
        ],
        "blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "23ed44734c21f96d0a3ebb1c8d9878bdc8536dcf",
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "7dc6968db72710efce361513510b972d366f8537",
        },
        "keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "10b6f0028a4648d066f61bc5308c18827e92a53ec270eaa835b54d9ceba71f77",
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "59439aa6b447f57608f823aa1f5a0b9ac84fe0e7f7f5e0590eced82a54644c94",
        },
        "imports": {
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": [
                "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": [
                "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
                "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
            ],
        },
        "endpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": [
                "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth.actual196_nine_prefix_four_output_is_nongrowth",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": [
                "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory.actual196_nine_prefix_four_predecessor_history",
            ],
        },
        "audits": [
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth.actual196_nine_prefix_four_output_is_nongrowth",
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory.actual196_nine_prefix_four_predecessor_history",
        ],
        "project": "Actual196ZeroGapActualNinePrefixFourHistory",
        "packet": "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history",
        "runtime": "serotine90-actual-nine-prefix-four-history",
        "workflow": ".github/workflows/research-serotine90-actual-nine-prefix-four-history.yml",
        "success": "EXACT_ACCEPTED_ACTUAL_NINE_PREFIX_FOUR_HISTORY_IMPORTS_READY",
        "report": "serotine90-actual-nine-prefix-four-history-verification.json",
        "acceptance": "serotine90-actual-nine-prefix-four-history-acceptance.json",
        "intake": "serotine90-actual-nine-prefix-four-history-intake.json",
        "log": "serotine90-actual-nine-prefix-four-history-verification.log",
        "fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history/restore_inputs.py": "de57acd31876a8848f430c828fb913920aa6f504",
            "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history/candidate-inputs.json": "a69f9a4ded9fc77de01a5babf7e5c80792a50ae8",
            "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history/preflight.py": "378d618abb6dbd4c8d6851ee809ec74ba7287451",
            "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history/check_result.py": "443633a38dd045887f2c328f7631cd7839eb3e65",
            "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history/collect_evidence.py": "7bf730a2a8be0b9313ab16c0fede884aa837c14f",
            ".github/workflows/research-serotine90-actual-nine-prefix-four-history.yml": "44333bff4bf958f34e5b4337f829f3dea864b09e",
            "lean/registry.d/Actual196ZeroGapActualNinePrefixFourHistory.json": "f2722d49a4da0135f9411bb7cc365704c955d8ad",
        },
        "source_checkpoints": {
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth": "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history/ZeroGapActualNinePrefixFourNongrowth.lean.txt",
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory": "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history/ZeroGapActualNinePrefixFourHistory.lean.txt",
        },
        "old_modules": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
        ],
        "old_keys": {
            "P196.Foundations.LychrelDigitSums": "24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "d135a3960f7e1d8f828ac7c04f750d395b3fac3691de9722e9a7183e6d7fdf6c",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "8946635bf3e636fbff62dc9581c58eaf5d3e11f4b1b98bd87815e185c4932211",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "727b2379ff324e08754be51a7a2808d58d82113dbe0555f11e9e1e3e50c50465",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "529d65960b63336ea6b183d2aa2c8668ed345ef196a5435d86be07b749b5826a",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "f46bc7844ebd15fefab49150c8fd8c263b1eb6ecee05ab26940945d9f0ff6978",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "5df27b15e4e6d6edf93742c87c511c711f3c72086026200cdc401c29940ae6f0",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "a8279f7f1b1c2ff751426f729ad1d76bc8f5318847fafa52ff3d360130edd237",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "a846878ba5113a8ffe86752dc5c4b3731c0d7dc187baf324043f960aa25a587b",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "611d95c10152f9279fd019af879f07fbf376c27382b88a1f500f2de6e2a14f33",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "da0d0229700c88d302ab0f9aabe2b5522eefcbaa266393cc5cd8afc884b919ef",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "5f3eb50db5080dae265edb91dafb23bfd3608f2bae983068c1493182003a4843",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "a83b26bc208291678ffde1da4a87d5949450acbd7ec4d45e10b2688b182b3c6d",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "b185f009948a29984fdec0ca3832a9b8ab74a814bb9274e250dd4cfc0dc16de9",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "efd2cfd85986f25107a381ffb0a2aa086bc6167758690b21d55a8fd03a470f76",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "082d2e0b6f94cd5733f723217e787a074fb97791dc5d812609c716a2c94bf807",
        },
        "old_blobs": {
            "P196.Foundations.LychrelDigitSums": "8a865176625283648a8a20dd2411ed77670eb0a2",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": "c8d49502c88190a2303c140be6ecf1bf260d715d",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": "1a5c1941a5313f44ba449c4189edd970e1e39b74",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": "dd5e29f4d1990b5d8ab8db8555d1c719c19dd2a6",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": "f5227207442af11eecd6af5382d06e75acb740b6",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": "46a5c0031ed8f6c0552054487d911f1ffabfc1ae",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": "f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": "5d74f76355ca5113a91bd49bfcc6f14de0c0db7d",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": "26ea0f690a6d8875499922414fc7e2f3cbdfa939",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": "4713bdc0e9426c9aa9152440eb83decdb8c36d95",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": "be2c8f0ab9e5c1969882fe4f3014ea721692a2b1",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": "ae5215f52d6f0a627a90ac389535ab6a7ce1c153",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": "25fafd5194feab2ba6af379010c430c5c16188fd",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": "76ea90f39386625e12bb06852308315df4fed6c1",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": "b72e51b71daeb40f7cb6c7ef919a6f31a1f04c99",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": "6926d9a0a563d3d69a6952f218630cbed41a0456",
        },
        "old_imports": {
            "P196.Foundations.LychrelDigitSums": [
                "Std",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent": [
                "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion": [
                "P196.Foundations.LychrelDigitSums",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases": [
                "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
                "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
                "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
                "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
            ],
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion": [
                "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
            ],
        },
        "old_owner_pins": {
            "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
            "lean/registry.d/Actual196ZeroGapPredecessorEntryParity.json": "c824bdc87528b85216fa2a11e5f6d2e975b07974",
            "lean/registry.d/Actual196ZeroGapTenOneEighteenExclusion.json": "935f5d333a6d3e6301619ff02b2f913916dbea08",
            "lean/registry.d/Actual196ZeroGapOddEvenAncestryExclusions.json": "0200d403a4ec4da59829fe121df1ebe79f0df1f2",
            "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineAncestryExclusion.json": "70407cd7a0d5756357865864e9912554d150bf39",
            "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryControl.json": "6d3e33767879b82f668d8a289e7421e581564119",
            "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryGrowthObstruction.json": "447307a614f63a42bec07e6ec89e613f53cc1f88",
            "lean/registry.d/Actual196ZeroGapSevenEightGrowthPredecessorStructure.json": "685d669195a877d2e1369327cc5bb94c6dc9ec2c",
            "lean/registry.d/Actual196ZeroGapSevenEightGrowthPrefixStructure.json": "242abf747bde90e503044a6aff8e41bfa45a9bf8",
            "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174",
            "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineNumericExclusion.json": "193aa54abd7495f143f5fc14bc127dd77643803a",
        },
        "old_provenance": [
            "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity",
            "P196.Foundations.IncomingCarry",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
        ],
        "old_imported_modules": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
            "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
        ],
        "nested_tags": [
            "prefix98",
            "ng333",
            "numeric",
        ],
        "old_absent": [
            "P196.Foundations.LychrelDigitSums",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
            "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
            "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
        ],
        "additional_fixed_files": {
            "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history/prefix_authority.py": "29669c967b10018b902b630efaf36e2d460505d7",
        },
        "raw_receipt_pins": {
            "artifact-bindings.json": {
                "bytes": 1123426,
                "sha256": "c47cb591a68bccf177686af9e6da45c0553d30426f8d4642382ca3129ff7ee9a",
            },
            "lean/.lake/kernel-replay-ok.json": {
                "bytes": 3888,
                "sha256": "92adc5c76660b5154112d86e3d3da3f17f4a9e2481f25ed9c3d00a2ca544a73b",
            },
            "serotine90-actual-nine-prefix-four-history-acceptance.json": {
                "bytes": 103694,
                "sha256": "f5b66bd0f18c11ee17a6aa5d33f50ed924ee9cc0daacbbcadc54361054330394",
            },
            "serotine90-actual-nine-prefix-four-history-verification.json": {
                "bytes": 815007,
                "sha256": "f8014b43043476d6adc998499ffa5386ab1141d4650cc9dc907bcd35d282a5d0",
            },
        },
    },
}

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


# Accepted original518675 authority; independent of the consumer's fresh targets.
CENTRALONE_PRODUCER = {
    "metadata": {
        "tag": "centralone",
        "source_commit": "ff5de2ebb26eab8571ad712630b47c0a0a123167",
        "source_tree": "99a1452e8693dd939d63246f631f76a8819d6d29",
        "base_commit": "a0b9631757278a69ee15a14eb1bd081e24ab68bb",
        "run_id": 51867597104,
        "job_id": 160356861231,
        "run_attempt": 1,
        "id": 17881195849,
        "name": "serotine90-nine-fifteen-central-one-ancestry-evidence-51867597104-1",
        "zip_bytes": 1341237412,
        "sha256": "0219c7fe816e1153325a9dca13138596de85d9dcf5186c174edc36cd9f1da921",
        "binding_count": 15809,
        "binding_pin": {
            "bytes": 5138504,
            "sha256": "525c466cb37c7cd1bf34f88b6b90aa3319c856a283e66673530117879f4c0361"
        },
        "ledger_pin": {
            "bytes": 6535,
            "sha256": "42fb48f8d6a7d313b31b86114e5502da47d7e8d0798556293b7af4edace7a972"
        },
        "expected_fresh_modules": 4,
        "expected_fresh_replays": 2,
        "expected_prior_replays": 2,
        "expected_audited_endpoints": 4,
        "source_git_blobs": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "ef336c593b8838b6b6f2c1cd1254eaa4f1c3961c",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "8b8f7aab65188f2d2f9f4bc5cba802f94c1ce1a7",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "5eb75bbe2670f295cb76794dee91ab509b3e4e88",
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "3da920a74627dddd9c48a0da5df4b247200c4ca3"
        },
        "accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "e1417daad26e0d0a8cc14ff77fcdf365bc9e4fad0ea380ae39f56f5901c17761",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "a42d739924b02fe465f4417efa21d9da56534ef2e1dee997631424c32f09e690",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "1de77c548fbcde7aba653fa94894a1266eec4062fcb777ef1521203d31fb685f",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "1f4b5e1da71f746e38699267c3ce38185a149284e976dec8fc2a401967e0444f"
        },
        "prior_accepted_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "e1417daad26e0d0a8cc14ff77fcdf365bc9e4fad0ea380ae39f56f5901c17761",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "a42d739924b02fe465f4417efa21d9da56534ef2e1dee997631424c32f09e690"
        },
        "new_first_replay_keys": {
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "1de77c548fbcde7aba653fa94894a1266eec4062fcb777ef1521203d31fb685f",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "1f4b5e1da71f746e38699267c3ce38185a149284e976dec8fc2a401967e0444f"
        },
        "report_pin": {
            "bytes": 822137,
            "sha256": "12e061205acea0516011f5ab47a7546ea9eb90365bcdd844bc7ca1b55440c52b"
        },
        "acceptance_pin": {
            "bytes": 1378213,
            "sha256": "2d563540164f49f23fd66a52dcc913f4de32b5c12adee205e58161ab37f54d9a"
        }
    },
    "packet": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry",
    "runtime": "serotine90-nine-fifteen-central-one-ancestry",
    "project": "Actual196ZeroGapNineFifteenCentralOneAncestry",
    "workflow": ".github/workflows/research-serotine90-nine-fifteen-central-one-ancestry.yml",
    "success": "EXACT_ACCEPTED_CENTRAL_ONE_ANCESTRY_INPUTS_READY",
    "report": "serotine90-nine-fifteen-central-one-ancestry-verification.json",
    "acceptance": "serotine90-nine-fifteen-central-one-ancestry-acceptance.json",
    "intake": "serotine90-nine-fifteen-central-one-ancestry-intake.json",
    "log": "serotine90-nine-fifteen-central-one-ancestry-verification.log",
    "prepare": "serotine90-nine-fifteen-central-one-ancestry-resume-prepare.json",
    "admit": "serotine90-nine-fifteen-central-one-ancestry-resume-intake.json",
    "modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne"
    ],
    "blobs": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "ef336c593b8838b6b6f2c1cd1254eaa4f1c3961c",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "8b8f7aab65188f2d2f9f4bc5cba802f94c1ce1a7",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "5eb75bbe2670f295cb76794dee91ab509b3e4e88",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "3da920a74627dddd9c48a0da5df4b247200c4ca3"
    },
    "imports": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": [
            "Lean",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": [
            "Lean",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": [
            "Lean",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": [
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne"
        ]
    },
    "endpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.growing_nine_entry_alternate_tail_central_one_impossible"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nine_branch_minimum_gap_central_one_has_no_four_predecessors"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": [
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne.actual196_nine_branch_minimum_gap_central_one_impossible"
        ]
    },
    "audits": [
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.growing_nine_entry_alternate_tail_central_one_impossible",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nine_branch_minimum_gap_central_one_has_no_four_predecessors",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne.actual196_nine_branch_minimum_gap_central_one_impossible"
    ],
    "source_audits": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.case011_suffix_certificate",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.case101_suffix_certificate",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.case111_suffix_certificate",
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.growing_nine_entry_alternate_tail_central_one_impossible"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": [
            "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nine_branch_minimum_gap_central_one_has_no_four_predecessors"
        ],
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": [
            "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne.actual196_nine_branch_minimum_gap_central_one_impossible"
        ]
    },
    "public_types": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible": "theorem four_predecessor_other_central_one_impossible\n    (q a b p : Nat → Nat) (L j : Nat)\n    (hq : Admissible L q) (ha : Admissible (L+1) a)\n    (hb : Admissible (L+1) b) (hp : Admissible (L+1) p)\n    (hgeom : L+1 = 2*j+14) (hj : 14 ≤ j)\n    (hqG : carry q L = 1)\n    (haNG : carry a (L+1) = 0) (hbNG : carry b (L+1) = 0)\n    (hpNG : carry p (L+1) = 0)\n    (hqa : ∀ i, i < L+1 → nextColumns q L i = a i)\n    (hab : ∀ i, i < L+1 → nextColumns a (L+1) i = b i)\n    (hbp : ∀ i, i < L+1 → nextColumns b (L+1) i = p i)\n    (hpNine : p 1 = 9)\n    (hhead : nextColumns p (L+1) 0 = 9 ∧\n      nextColumns p (L+1) 1 = 9 ∧ nextColumns p (L+1) 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p (L+1) i = 9)\n    (hTail : nextColumns p (L+1) j = 4 ∧\n      ((nextColumns p (L+1) (j+1) = 8 ∧\n        nextColumns p (L+1) (j+2) = 16) ∨\n       (nextColumns p (L+1) (j+1) = 17 ∧\n        (nextColumns p (L+1) (j+2) = 7 ∨\n         nextColumns p (L+1) (j+2) = 16))) ∧\n      nextColumns p (L+1) (j+3) = 5 ∧\n      nextColumns p (L+1) (j+4) = 9 ∧\n      nextColumns p (L+1) (j+5) = 13 ∧\n      nextColumns p (L+1) (j+6) = 11) : False",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.growing_nine_entry_alternate_tail_central_one_impossible": "theorem growing_nine_entry_alternate_tail_central_one_impossible\n    (b p : Nat → Nat) (B W j : Nat)\n    (hb : Admissible B b) (hp : Admissible W p)\n    (hj : 14 ≤ j)\n    (hbG : carry b B = 1) (hpNG : carry p W = 0)\n    (hw : nextWidth b B = W)\n    (hbp : ∀ i, i < W → nextColumns b B i = p i)\n    (hgeom : W = 2*j+14) (hpNine : p 1 = 9)\n    (hhead : nextColumns p W 0 = 9 ∧\n      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hTail : nextColumns p W j = 4 ∧\n      (nextColumns p W (j+1) = 8 ∨ nextColumns p W (j+1) = 17) ∧\n      (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16) ∧\n      nextColumns p W (j+3) = 5 ∧\n      nextColumns p W (j+4) = 9 ∧\n      nextColumns p W (j+5) = 13 ∧\n      nextColumns p W (j+6) = 11) : False",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nine_branch_minimum_gap_central_one_has_no_four_predecessors": "theorem nine_branch_minimum_gap_central_one_has_no_four_predecessors\n    (q a b p : Nat → Nat) (Q A B W j : Nat)\n    (hq : Admissible Q q) (ha : Admissible A a)\n    (hb : Admissible B b) (hp : Admissible W p)\n    (hwQA : nextWidth q Q = A)\n    (hwAB : nextWidth a A = B)\n    (hwBP : nextWidth b B = W)\n    (hqa : ∀ i, i < A → nextColumns q Q i = a i)\n    (hab : ∀ i, i < B → nextColumns a A i = b i)\n    (hbp : ∀ i, i < W → nextColumns b B i = p i)\n    (hgeom : W = 2*j+14) (hj : 14 ≤ j)\n    (hpNG : carry p W = 0) (hpNine : p 1 = 9)\n    (hhead : nextColumns p W 0 = 9 ∧\n      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hTail : nextColumns p W j = 4 ∧\n      (nextColumns p W (j+1) = 8 ∨ nextColumns p W (j+1) = 17) ∧\n      (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16) ∧\n      nextColumns p W (j+3) = 5 ∧\n      nextColumns p W (j+4) = 9 ∧\n      nextColumns p W (j+5) = 13 ∧\n      nextColumns p W (j+6) = 11) : False",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne.actual196_nine_branch_minimum_gap_central_one_impossible": "theorem actual196_nine_branch_minimum_gap_central_one_impossible\n    (k : Nat) (d p : Nat → Nat) (W j : Nat)\n    (hcan : Canonical (orbit 196 k) d W)\n    (hrep : ∀ i, i < W → columnSum d W i = p i)\n    (hgeom : W = 2*j+14) (hj : 14 ≤ j)\n    (hpNine : p 1 = 9)\n    (hhead : nextColumns p W 0 = 9 ∧\n      nextColumns p W 1 = 9 ∧ nextColumns p W 2 = 10)\n    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p W i = 9)\n    (hTail : nextColumns p W j = 4 ∧\n      (nextColumns p W (j+1) = 8 ∨ nextColumns p W (j+1) = 17) ∧\n      (nextColumns p W (j+2) = 7 ∨ nextColumns p W (j+2) = 16) ∧\n      nextColumns p W (j+3) = 5 ∧\n      nextColumns p W (j+4) = 9 ∧\n      nextColumns p W (j+5) = 13 ∧\n      nextColumns p W (j+6) = 11) : False"
    },
    "argument_counts": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible": 23,
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.growing_nine_entry_alternate_tail_central_one_impossible": 17,
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nine_branch_minimum_gap_central_one_has_no_four_predecessors": 26,
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne.actual196_nine_branch_minimum_gap_central_one_impossible": 13
    },
    "result_types": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible": "False",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne.growing_nine_entry_alternate_tail_central_one_impossible": "False",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne.nine_branch_minimum_gap_central_one_has_no_four_predecessors": "False",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne.actual196_nine_branch_minimum_gap_central_one_impossible": "False"
    },
    "keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "e1417daad26e0d0a8cc14ff77fcdf365bc9e4fad0ea380ae39f56f5901c17761",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "a42d739924b02fe465f4417efa21d9da56534ef2e1dee997631424c32f09e690",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "1de77c548fbcde7aba653fa94894a1266eec4062fcb777ef1521203d31fb685f",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "1f4b5e1da71f746e38699267c3ce38185a149284e976dec8fc2a401967e0444f"
    },
    "prior_keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "e1417daad26e0d0a8cc14ff77fcdf365bc9e4fad0ea380ae39f56f5901c17761",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "a42d739924b02fe465f4417efa21d9da56534ef2e1dee997631424c32f09e690"
    },
    "new_keys": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "1de77c548fbcde7aba653fa94894a1266eec4062fcb777ef1521203d31fb685f",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "1f4b5e1da71f746e38699267c3ce38185a149284e976dec8fc2a401967e0444f"
    },
    "source_checkpoints": {
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/ZeroGapNineFifteenOtherCentralOneSuffixCertificates.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/ZeroGapNineFifteenGrowingCentralOne.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/ZeroGapNineFifteenUniformAncestryCentralOne.lean.txt",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNineFifteenUniformAncestryCentralOne": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/ZeroGapActualNineFifteenUniformAncestryCentralOne.lean.txt"
    },
    "old_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
        "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
        "P196.Foundations.LychrelDigitSums"
    ],
    "old_imported_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourHistory",
        "P196.Actual196NongrowthAdjacency.ZeroGapActualNinePrefixFourNongrowth",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineNumericExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapNineZeroFourPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightEvenBoundaryGrowthObstruction",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPredecessorStructure",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthPrefixStructure",
        "P196.Actual196NongrowthAdjacency.ZeroGapSmallPrefixDescent",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneEighteenExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenOneNineAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenTenEighteenAncestryExclusion",
        "P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNinePredecessor",
        "P196.Foundations.LychrelDigitSums"
    ],
    "old_retained_modules": [
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction"
    ],
    "old_provenance": [
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine",
        "P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip",
        "P196.Actual196NongrowthAdjacency.ZeroGapSixPredecessorParity",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenAfterFourExit",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourth",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenEarlierFourthPhysical",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFirstExit",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenFourMarkerTransport",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGrowthPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenNineContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenPredecessor",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSixthContinuation",
        "P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenZeroMarkerObstruction",
        "P196.Foundations.IncomingCarry"
    ],
    "old_owner_pins": {
        "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "d83e7e2e414ff2a1965910ff92f02e1599dd1ab7",
        "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "ce98b54636c1c7a8fe56344697aba5be484e4174",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "a2e9398038bba19ef7375bd7af6b6b0fa4bb95c8",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "6a63580989c876239ffc14977e2a713f3687dd70",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "17f9586d020b76ba4891b03f3213e55728e55a18",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "30ea821efdbfef9cfe24d5a42b4e1580917104f0",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenZeroMarkerControl.json": "ce0197a4db03c7713d4f57b35626f7b2adbc325f",
        "lean/registry.d/Actual196ZeroGapNineFifteenMinimumGapHistoryControl.json": "397aa5d3e4238e9776eff9e8891d03d30ff839d4",
        "lean/registry.d/Actual196ZeroGapPredecessorEntryParity.json": "c824bdc87528b85216fa2a11e5f6d2e975b07974",
        "lean/registry.d/Actual196ZeroGapTenOneEighteenExclusion.json": "935f5d333a6d3e6301619ff02b2f913916dbea08",
        "lean/registry.d/Actual196ZeroGapOddEvenAncestryExclusions.json": "0200d403a4ec4da59829fe121df1ebe79f0df1f2",
        "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineAncestryExclusion.json": "70407cd7a0d5756357865864e9912554d150bf39",
        "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryControl.json": "6d3e33767879b82f668d8a289e7421e581564119",
        "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryGrowthObstruction.json": "447307a614f63a42bec07e6ec89e613f53cc1f88",
        "lean/registry.d/Actual196ZeroGapSevenEightGrowthPredecessorStructure.json": "685d669195a877d2e1369327cc5bb94c6dc9ec2c",
        "lean/registry.d/Actual196ZeroGapSevenEightGrowthPrefixStructure.json": "242abf747bde90e503044a6aff8e41bfa45a9bf8",
        "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineNumericExclusion.json": "193aa54abd7495f143f5fc14bc127dd77643803a",
        "lean/registry.d/Actual196ZeroGapNineFifteenGrowingFourEightSevenFive.json": "dd1ca35d1cb9bd2aa7de59b9fef42cad30f0b6b0",
        "lean/registry.d/Actual196ZeroGapActualNinePrefixFourHistory.json": "f2722d49a4da0135f9411bb7cc365704c955d8ad",
        "lean/registry.d/Actual196ZeroGapNineFifteenUniformFourAncestorEleven.json": "2c905e698f7c5355d2ed6a0cbd35f01c8e2985e7"
    },
    "old_owner_donors": {
        "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json": "uniform",
        "lean/registry.d/Actual196ZeroGapNongrowthPredecessorHistory.json": "uniform",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenProfiles.json": "uniform",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenNineContinuation.json": "uniform",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenSixthContinuation.json": "uniform",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenExitContinuation.json": "uniform",
        "lean/registry.d/Actual196ZeroGapTwoSevenSevenSevenZeroMarkerControl.json": "uniform",
        "lean/registry.d/Actual196ZeroGapNineFifteenMinimumGapHistoryControl.json": "uniform",
        "lean/registry.d/Actual196ZeroGapPredecessorEntryParity.json": "history",
        "lean/registry.d/Actual196ZeroGapTenOneEighteenExclusion.json": "history",
        "lean/registry.d/Actual196ZeroGapOddEvenAncestryExclusions.json": "history",
        "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineAncestryExclusion.json": "history",
        "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryControl.json": "history",
        "lean/registry.d/Actual196ZeroGapSevenEightEvenBoundaryGrowthObstruction.json": "history",
        "lean/registry.d/Actual196ZeroGapSevenEightGrowthPredecessorStructure.json": "history",
        "lean/registry.d/Actual196ZeroGapSevenEightGrowthPrefixStructure.json": "history",
        "lean/registry.d/Actual196ZeroGapEighteenZeroNineNineNumericExclusion.json": "history",
        "lean/registry.d/Actual196ZeroGapNineFifteenGrowingFourEightSevenFive.json": "uniform",
        "lean/registry.d/Actual196ZeroGapActualNinePrefixFourHistory.json": "history",
        "lean/registry.d/Actual196ZeroGapNineFifteenUniformFourAncestorEleven.json": "uniform"
    },
    "old_authority_helpers": {
        "uniform": {
            "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/uniform_authority.py",
            "git_blob": "d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb"
        },
        "history": {
            "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/history_authority.py",
            "git_blob": "de57acd31876a8848f430c828fb913920aa6f504"
        },
        "prefix": {
            "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/prefix_authority.py",
            "git_blob": "29669c967b10018b902b630efaf36e2d460505d7"
        },
        "pending": {
            "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/prepare_pending_core.py",
            "git_blob": "f0fb369888482bba759cefe47fd62e77902c6ce4"
        },
        "pending_authority": {
            "path": "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/pending_original_authority.py",
            "git_blob": "334519f1f7d59aa3a6d62e01468044d39176100d"
        }
    },
    "raw_receipt_pins": {
        "artifact-bindings.json": {
            "bytes": 5138504,
            "sha256": "525c466cb37c7cd1bf34f88b6b90aa3319c856a283e66673530117879f4c0361"
        },
        "lean/.lake/kernel-replay-ok.json": {
            "bytes": 6535,
            "sha256": "42fb48f8d6a7d313b31b86114e5502da47d7e8d0798556293b7af4edace7a972"
        },
        "serotine90-nine-fifteen-central-one-ancestry-acceptance.json": {
            "bytes": 1378213,
            "sha256": "2d563540164f49f23fd66a52dcc913f4de32b5c12adee205e58161ab37f54d9a"
        },
        "serotine90-nine-fifteen-central-one-ancestry-intake.json": {
            "bytes": 3989076,
            "sha256": "05e4f7aa15ba8ebf86a18697c7e42f41161c8a71145c5456d2d4ad45e1c45ec6"
        },
        "serotine90-nine-fifteen-central-one-ancestry-resume-intake.json": {
            "bytes": 2643675,
            "sha256": "d680120792ff694b8aed099d086901464f2db0e528879ff2c5af682c3fd7064b"
        },
        "serotine90-nine-fifteen-central-one-ancestry-resume-prepare.json": {
            "bytes": 2632931,
            "sha256": "4925bed2e4f9d44bcefb3966299f889b87524a22b13b681e6d6ba1172ff87030"
        },
        "serotine90-nine-fifteen-central-one-ancestry-verification.json": {
            "bytes": 822137,
            "sha256": "12e061205acea0516011f5ab47a7546ea9eb90365bcdd844bc7ca1b55440c52b"
        }
    },
    "raw_receipt_git_blobs": {
        "artifact-bindings.json": "664e0f3598a2d469c67fc5c5818dce0a4697bcad",
        "lean/.lake/kernel-replay-ok.json": "4e6549d572829c80184a6505df0ac37a6a87938a",
        "serotine90-nine-fifteen-central-one-ancestry-acceptance.json": "d7c362cb8db33255b36f7e8294843c24ae9806eb",
        "serotine90-nine-fifteen-central-one-ancestry-intake.json": "b3ce581ef075df76fe49a93411e0daafe6cc2f86",
        "serotine90-nine-fifteen-central-one-ancestry-resume-intake.json": "7345bfa51241cf7d233c97d679ba32d676b7f886",
        "serotine90-nine-fifteen-central-one-ancestry-resume-prepare.json": "a04bae107ae3621caef97a315d3a442f36d9d023",
        "serotine90-nine-fifteen-central-one-ancestry-verification.json": "1fd5be46fb79fc1d48139aaca311786f7927f596"
    },
    "fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/restore_inputs.py": "1ea819387b2f0ce9a8c72dd1e5c1d94251488e35",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/candidate-inputs.json": "7a0b36a9e6694a161897c215abff0e9fcc8200a5",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/preflight.py": "0c36db0401d23bbf840ca96dfb2ee039dceacb08",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/check_result.py": "6c0b5b0c4e89a99462b51d9dd9c7ed8358ea2a73",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/collect_evidence.py": "af7a12fefaffce2631fe20558996a4113d1d7f84",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/workflow.yml": "5f04112bdb7da198efd15138adb7f41c97de309b",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/registry.json": "525e8fc1362b37e1f3a5053045ca6b52ea554c41"
    },
    "additional_fixed_files": {
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/resume_original.py": "a37962563977fd5e1a569722df7c98579a9253ca",
        ".github/workflows/research-serotine90-nine-fifteen-central-one-ancestry.yml": "ef266651cc7e0f0cd0ec097f5e78db067ccf5132",
        "lean/registry.d/Actual196ZeroGapNineFifteenCentralOneAncestry.json": "525e8fc1362b37e1f3a5053045ca6b52ea554c41",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/uniform_authority.py": "d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/history_authority.py": "de57acd31876a8848f430c828fb913920aa6f504",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/prefix_authority.py": "29669c967b10018b902b630efaf36e2d460505d7",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/prepare_pending_core.py": "f0fb369888482bba759cefe47fd62e77902c6ce4",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/pending_original_authority.py": "334519f1f7d59aa3a6d62e01468044d39176100d"
    }
}

CENTRALONE_FAILED = {
    "producer": {
        "source_commit": "7ef5f7adc24a01c662c888706502c2c16d0aa065",
        "source_tree": "cbe7b7565314418cc779f753825d3c059de63902",
        "base_commit": "b7c16bdaa5d61f1746c55fa49ecc54d82e63b5c8",
        "run_id": 51862043464,
        "job_id": 160339051856,
        "run_attempt": 1,
        "artifact_id": 17878208472,
        "artifact_name": "serotine90-nine-fifteen-central-one-ancestry-evidence-51862043464-1",
        "zip_bytes": 669976428,
        "zip_sha256": "a391b42c4d524afbca0d4845a84cf1104cf04c772406cd612d2e5cead1b29e42"
    },
    "rawpins": {
        "artifact-bindings.json": {
            "bytes": 2502828,
            "computed_git_blob": "f04a1ff0caa8cf4179754bbd22f79280d24be53e",
            "sha256": "39aaa2ff9d6166fb1d5daf98e369504670d70274165ab2fed5d27ec12a027ae5"
        },
        "lean/.lake/kernel-replay-ok.json": {
            "bytes": 6231,
            "computed_git_blob": "caece6b2b4242de4238f536fbe5655ac161429c4",
            "sha256": "e44049c8f641a9c0cca9df45e4330caf697dc32167f2a705ca620d862b803ba7"
        },
        "serotine90-nine-fifteen-central-one-ancestry-intake.json": {
            "bytes": 3980523,
            "computed_git_blob": "4093fb597bcc15b5aa1e77086f0bb890f54dd59b",
            "sha256": "e8b42e8d806e9dc375a0fe780ea1beb5dbdf36e5a290e8c7cf44fb08ab1ccc4f"
        },
        "serotine90-nine-fifteen-central-one-ancestry-verification.json": {
            "bytes": 819484,
            "computed_git_blob": "cb758ce763751f5634674ee17fb830d3087a1cf8",
            "sha256": "85d73769601a16c53cb9dd0f9d3ffe3f260c529d35f15d23250588b9af25dd78"
        }
    },
    "binding_count": 7885,
    "workflow_git_blobs": {
        ".github/workflows/research-serotine90-nine-fifteen-central-one-ancestry.yml": "abc654fef6f6477978326b30aa595c3ad6d8ddd4",
        "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry/workflow.yml": "abc654fef6f6477978326b30aa595c3ad6d8ddd4"
    },
    "helper_git_blob": "a37962563977fd5e1a569722df7c98579a9253ca",
    "changing_intake_fields": [
        "carrier_commit",
        "candidate_base_commit",
        "candidate_manifest",
        "installed_dependency_fingerprints",
        "protected_checkout_files",
        "protected_absent_agents_files"
    ]
}

PRODUCERS["centralone"] = CENTRALONE_PRODUCER

def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record(data):
    return {"bytes": len(data), "sha256": sha(data)}


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def source_path(module):
    return "lean/" + module.replace(".", "/") + ".lean"


def object_stem(module):
    return "lean/.lake/build/lib/lean/" + module.replace(".", "/")


def build_paths(module):
    stem = object_stem(module)
    ir = "lean/.lake/build/ir/" + module.replace(".", "/")
    return [stem + suffix for suffix in
            (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")] + [
                ir + ".c", ir + ".c.hash"]


def safe_path(base, relative):
    parts = Path(relative).parts
    require(parts and not Path(relative).is_absolute(), "Invalid relative path")
    require(".." not in parts, "Parent traversal rejected")
    current = base
    for part in parts:
        current = current / part
        require(not current.is_symlink(), "Symlink rejected: " + relative)
    return current


# Equal immutable file contents share storage, but every original read still runs.
# The full bytes are compared after hashing; no path or validation result is cached.
_ORIGINAL_BYTES_POOL = {}


def intern_original_bytes(data):
    require(type(data) is bytes, "Original reader did not return immutable bytes")
    identity = (len(data), sha(data))
    previous = _ORIGINAL_BYTES_POOL.get(identity)
    if previous is None:
        _ORIGINAL_BYTES_POOL[identity] = data
        return data
    require(previous == data, "Equal original byte identities have different contents")
    return previous


def share_original_reader(reader):
    require(callable(reader), "Original guarded reader is unavailable")

    def read(base, relative):
        return intern_original_bytes(reader(base, relative))

    return read


def regular_bytes(base, relative):
    path = safe_path(base, relative)
    require(path.is_file(), "Missing regular file: " + relative)
    return intern_original_bytes(path.read_bytes())


def check_pin(data, pin, label):
    size, digest = pin
    require(len(data) == size, "Size mismatch: " + label)
    require(sha(data) == digest, "SHA256 mismatch: " + label)


def check_record(data, row, label):
    require(isinstance(row, dict), "Invalid file binding: " + label)
    check_pin(data, (row["bytes"], row["sha256"]), label)


def parse_json(data, label):
    value = json.loads(data)
    require(isinstance(value, dict), "JSON object required: " + label)
    return value


def replay_key(olean, trace):
    return sha(TOOLCHAIN.encode() + olean + trace)


def validate_report(report, commit):
    require(report["schema"] == 1, "Unexpected canonical report schema")
    require(report["source_commit"] == commit, "Canonical source commit mismatch")
    require(report["toolchain"] == TOOLCHAIN, "Canonical toolchain mismatch")
    require(report["status"] == "passed", "Canonical report did not pass")
    require(report["errors"] == [], "Canonical report contains errors")
    require(set(report["allowed_axioms"]) == AXIOMS, "Canonical axiom policy mismatch")
    require(report["verification_script_sha256"] == CONTROL_PINS["tools/verify.py"],
            "Canonical verifier hash mismatch")
    require(report["verification_support_sha256"]["lean_source.py"]
            == CONTROL_PINS["tools/lean_source.py"], "Source parser hash mismatch")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        row = report["phases"][phase]
        require(row["status"] == "passed", "Canonical phase failed: " + phase)
        require(row.get("errors", []) == [], "Canonical phase errors: " + phase)
    require(report["phases"]["build"]["returncode"] == 0, "Canonical build failed")
    require(report["phases"]["kernel_replay"]["incomplete_count"] == 0,
            "Canonical replay incomplete")


def write_receipt(path, state):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".writing")
    require(not temporary.exists() and not temporary.is_symlink(),
            "Receipt temporary path already exists")
    with temporary.open("x", encoding="utf-8") as stream:
        json.dump(state, stream, indent=2, sort_keys=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def install_exact(root, relative, data):
    dest = safe_path(root, relative)
    if dest.exists():
        require(dest.is_file() and dest.read_bytes() == data,
                "Different preexisting destination: " + relative)
    else:
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("xb") as stream:
            stream.write(data)
    require(regular_bytes(root, relative) == data, "Installed readback mismatch: " + relative)


def installed_file_fingerprint(root, name):
    path = safe_path(root, name)
    data = regular_bytes(root, name)
    stat = path.stat()
    return {
        **record(data),
        "inode": stat.st_ino,
        "device": stat.st_dev,
        "size": stat.st_size,
        "mtime_ns": stat.st_mtime_ns,
        "ctime_ns": stat.st_ctime_ns,
    }


def producer_metadata(tag):
    require(tag in PRODUCER_TAGS, "Unknown original producer tag")
    return dict(PRODUCERS[tag]["metadata"])


def producer_receipt(tag):
    spec = PRODUCERS[tag]
    return {
        **producer_metadata(tag),
        "validated_fresh_modules": list(spec["modules"]),
        "validated_fresh_keys": dict(spec["keys"]),
        "validated_audited_endpoints": list(spec["audits"]),
        "official_acceptance": True,
    }


def declared_audits(module, raw):
    names = re.findall(r"^\s*#print\s+axioms\s+([A-Za-z0-9_.]+)\s*$",
                       raw.decode(), re.MULTILINE)
    return [name if name.startswith(module + ".") else module + "." + name for name in names]


def load_pinned_parser(root):
    for name, pin in CONTROL_PINS.items():
        require(sha(regular_bytes(root, name)) == pin, "Canonical control hash differs: " + name)
    require(regular_bytes(root, "lean/lean-toolchain").decode().strip() == TOOLCHAIN,
            "Pinned toolchain differs")
    spec = importlib.util.spec_from_file_location(
        "serotine90_f8_pinned_source_parser", safe_path(root, "tools/lean_source.py"))
    require(spec is not None and spec.loader is not None, "Pinned source parser unavailable")
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    return parser


def require_producer_pins(tag):
    if tag == "centralone":
        require_centralone_producer_pins()
        return
    require(tag in PRODUCER_TAGS, "Unknown original producer")
    spec, metadata = PRODUCERS[tag], producer_metadata(tag)
    require(metadata["tag"] == tag and metadata["run_attempt"] == 1
            and metadata["expected_fresh_modules"] == metadata["expected_fresh_replays"] == 2
            and metadata["expected_audited_endpoints"] == 2
            and len(spec["modules"]) == len(spec["audits"]) == 2
            and metadata["source_git_blobs"] == spec["blobs"]
            and metadata["accepted_replay_keys"] == spec["keys"]
            and set(spec["modules"]) == set(spec["blobs"]) == set(spec["keys"]),
            "Original complete two-root producer identity differs")
    for field in ("source_commit", "source_tree", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]),
                "Unresolved original producer commit: " + tag + "/" + field)
    for field in ("id", "run_id", "job_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved original numeric identity: " + tag + "/" + field)
    require(re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"])
            and metadata["name"] == spec["runtime"] + "-evidence-"
                + str(metadata["run_id"]) + "-" + str(metadata["run_attempt"]),
            "Original artifact name or recorded ZIP digest differs")
    for pin in spec["raw_receipt_pins"].values():
        require(set(pin) == {"bytes", "sha256"} and type(pin["bytes"]) is int
                and pin["bytes"] > 0 and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                "Unresolved original raw receipt")
    for blob in [*spec["blobs"].values(), *spec["fixed_files"].values(),
                 *spec["additional_fixed_files"].values()]:
        require(re.fullmatch(r"[0-9a-f]{40}", blob), "Unresolved original source/wrapper")
    for key in [*spec["keys"].values(), *spec["old_keys"].values()]:
        require(re.fullmatch(r"[0-9a-f]{64}", key), "Unresolved original accepted key")
    require(len(spec["old_modules"]) == (13 if tag == "uniform" else 16)
            and set(spec["old_modules"]) == set(spec["old_keys"]) == set(spec["old_blobs"])
            and set(spec["old_modules"]) == set(spec["old_imports"]),
            "Original restored source map differs")


def require_application_target_pins():
    require(PRODUCER_TAGS == ["uniform", "history", "centralone"]
            and len(APPLICATION_MODULES) == 7 and len(APPLICATION_AUDITS) == 9
            and APPLICATION_AUDITS == [
                e for m in APPLICATION_MODULES for e in APPLICATION_ENDPOINTS[m]]
            and list(APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [23, 17, 26, 13, 13, 0, 27, 5, 11]
            and set(APPLICATION_PUBLIC_TYPES) == set(APPLICATION_RESULT_TYPES)
                == set(APPLICATION_AUDITS),
            "Fresh complete23/17/26/13/13/0/27/5/11 audit scope differs")
    require(set(APPLICATION_MODULES) == set(APPLICATION_BLOBS)
            == set(APPLICATION_IMPORTS) == set(APPLICATION_ENDPOINTS)
                == set(APPLICATION_SOURCE_AUDITS) == set(APPLICATION_FRESH_DEPENDENCIES),
            "Fresh source/import/endpoint maps differ")
    require(len(APPLICATION_ACCEPTED_MODULES) == len(set(APPLICATION_ACCEPTED_MODULES)) == 34
            and set(APPLICATION_ACCEPTED_MODULES) == set(APPLICATION_ACCEPTED_KEYS)
                == set(APPLICATION_ACCEPTED_SOURCE_BLOBS) == set(APPLICATION_ACCEPTED_IMPORTS)
                == set(APPLICATION_MODULE_DONORS) == set(APPLICATION_ACCEPTANCE_AUTHORITIES)
            and len(APPLICATION_IMPORTED_MODULES) == 26
            and APPLICATION_IMPORTED_KEYS == {
                m: APPLICATION_ACCEPTED_KEYS[m] for m in APPLICATION_IMPORTED_MODULES}
            and APPLICATION_RETAINED_NOT_IMPORTED_MODULES == [
                m for m in APPLICATION_ACCEPTED_MODULES if m not in APPLICATION_IMPORTED_MODULES]
            and len(APPLICATION_RETAINED_NOT_IMPORTED_MODULES) == 8,
            "Exact imported26/restored34 source scope differs")
    require(APPLICATION_STANDARD_IMPORTS == ["Std", "Lean"]
            and APPLICATION_FRESH_DEPENDENCIES == {
                m: [d for d in APPLICATION_IMPORTS[m] if d in APPLICATION_MODULES]
                for m in APPLICATION_MODULES}
            and all(all(APPLICATION_MODULES.index(d) < i
                        for d in APPLICATION_FRESH_DEPENDENCIES[m])
                    for i, m in enumerate(APPLICATION_MODULES)),
            "Pinned standard imports or ordered fresh dependency DAG differs")
    require(all(len(APPLICATION_SOURCE_AUDITS[m])
                    == len(set(APPLICATION_SOURCE_AUDITS[m]))
                and all(e.startswith(m + ".") for e in APPLICATION_SOURCE_AUDITS[m])
                and [e for e in APPLICATION_SOURCE_AUDITS[m] if e in APPLICATION_AUDITS]
                    == APPLICATION_ENDPOINTS[m]
                for m in APPLICATION_MODULES),
            "Exact source print declarations and selected full audits differ")
    closure, visited, todo = set(), set(), list(APPLICATION_MODULES)
    imports = {**APPLICATION_ACCEPTED_IMPORTS, **APPLICATION_IMPORTS}
    while todo:
        module = todo.pop()
        if module in visited:
            continue
        visited.add(module)
        for name in imports[module]:
            if name in APPLICATION_STANDARD_IMPORTS:
                continue
            require(name in imports, "Unresolved actual import: " + name)
            if name in APPLICATION_ACCEPTED_MODULES:
                closure.add(name)
            todo.append(name)
    require(closure == set(APPLICATION_IMPORTED_MODULES)
            and set(APPLICATION_MODULES).isdisjoint(APPLICATION_ACCEPTED_MODULES)
            and set(APPLICATION_PROVENANCE_ONLY_MODULES).isdisjoint(APPLICATION_IMPORTED_MODULES),
            "Actual recursive import closure differs")
    require(sum(d == "uniform" for d in APPLICATION_MODULE_DONORS.values()) == 15
            and sum(d == "history" for d in APPLICATION_MODULE_DONORS.values()) == 15
            and sum(d == "centralone" for d in APPLICATION_MODULE_DONORS.values()) == 4
            and APPLICATION_MODULE_DONORS[FOUNDATION] == "uniform"
            and len(APPLICATION_OWNER_PINS) == 21
            and set(APPLICATION_OWNER_DONORS) == set(APPLICATION_OWNER_PINS)
            and len(APPLICATION_SHARED_MODULES) == 3
            and APPLICATION_KNOWN_ABSENT_KEYS == {FOUNDATION: APPLICATION_ACCEPTED_KEYS[FOUNDATION]},
            "Selected original delivery/ownership/known-absence scope differs")
    for blob in [*APPLICATION_BLOBS.values(), *APPLICATION_ACCEPTED_SOURCE_BLOBS.values(),
                 *APPLICATION_OWNER_PINS.values(),
                 *[row["git_blob"] for row in APPLICATION_AUTHORITY_HELPERS.values()]]:
        require(re.fullmatch(r"[0-9a-f]{40}", blob), "Unresolved source or authority pin")
    for key in APPLICATION_ACCEPTED_KEYS.values():
        require(re.fullmatch(r"[0-9a-f]{64}", key), "Unresolved accepted replay key")
    for tag in PRODUCER_TAGS:
        require_producer_pins(tag)


def require_application_audit_contract(manifest, module, raw):
    require(module in APPLICATION_MODULES
            and manifest["audit_explicit_argument_counts"] == APPLICATION_EXPLICIT_ARGUMENT_COUNTS
            and manifest["audit_public_types"] == APPLICATION_PUBLIC_TYPES
            and manifest["audit_result_types"] == APPLICATION_RESULT_TYPES
            and manifest["source_audit_declarations"] == APPLICATION_SOURCE_AUDITS,
            "Unspecialized audit contract differs")
    text = raw.decode("utf-8")
    for endpoint in APPLICATION_ENDPOINTS[module]:
        public_type = APPLICATION_PUBLIC_TYPES[endpoint]
        require(text.count(public_type) == 1 and public_type.rstrip().endswith(APPLICATION_RESULT_TYPES[endpoint].rstrip()),
                "Complete original theorem header is absent or specialized: " + endpoint)
    require(declared_audits(module, raw) == APPLICATION_SOURCE_AUDITS[module],
            "Complete ordered source audit declarations differ")


def application_input_path(module, name):
    require(module in APPLICATION_ACCEPTED_MODULES
            and name in [source_path(module), *build_paths(module)],
            "Invalid selected original input path")
    return name


def load_authorities(root):
    # Check every local helper before importing any original code. No original main is invoked.
    for row in APPLICATION_AUTHORITY_HELPERS.values():
        require(git_blob(regular_bytes(root, row["path"])) == row["git_blob"],
                "Byte-exact original authority helper differs: " + row["path"])
    authorities = {}
    for tag in ("uniform", "history", "pending"):
        row = APPLICATION_AUTHORITY_HELPERS[tag]
        spec = importlib.util.spec_from_file_location(
            "serotine90_applications_original_" + tag, safe_path(root, row["path"]))
        require(spec is not None and spec.loader is not None, "Original helper loader unavailable")
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        require(module.__name__ != "__main__", "An original main may not run")
        authorities[tag] = module
    for tag in ("uniform", "history"):
        module = authorities[tag]
        require(module.TOOLCHAIN == TOOLCHAIN and module.CONTROLS == CONTROLS
                and module.CONTROL_PINS == CONTROL_PINS and module.LEDGER == LEDGER
                and module.AXIOMS == AXIOMS, "Original authority/control APIs differ: " + tag)
    authorities["uniform"].require_bc77_producer_pins()
    authorities["uniform"].require_uniform_target_pins()
    authorities["history"].require_actual_producer_pins()
    authorities["history"].require_actual_target_pins()
    packet = safe_path(root, APPLICATION_PACKET)
    authorities["prefix"] = authorities["history"].load_actual_prefix_authority(packet)
    for module in (authorities["uniform"], authorities["history"],
                   authorities["prefix"], authorities["pending"].t):
        module.regular_bytes = share_original_reader(module.regular_bytes)
    return authorities


def original_nested_bundle(tag, directory, authorities, parser):
    authority = authorities[tag]
    if tag == "uniform":
        prefix = "original/bc77/"
        bundle = authority.read_bc77_producer_packet(safe_path(directory, prefix))
        report, acceptance, intake, ledger = authority.validate_bc77_producer(bundle, parser)
        pending_state = {"used_original_files": {}}
        pending_prefix = "original/compiled-core-budget02/"
        failed, failed_nested, failed_intake, failed_ledger_raw = (
            authorities["pending"].authenticate_original(
                safe_path(directory, pending_prefix), pending_state))
        require(failed_nested == bundle["payload"],
                "Compiled-core original and staged original bc77 disagree")
        return {"prefix": prefix, "payload": bundle["payload"], "binding": bundle["binding"],
                "report": report, "acceptance": acceptance, "intake": intake, "ledger": ledger,
                "bundle": bundle, "failed_prefix": pending_prefix, "failed": failed,
                "failed_intake": failed_intake, "failed_ledger_raw": failed_ledger_raw,
                "failed_authentication": pending_state}
    branches = {}
    for child in authority.ACTUAL_PRODUCER_TAGS:
        prefix = "original/" + child + "/"
        bundle = authority.read_actual_original_packet(
            safe_path(directory, prefix), child, authorities["prefix"])
        if child == "prefix98":
            result = authority.validate_actual_prefix_producer(bundle, parser, authorities["prefix"])
        elif child == "ng333":
            result = authority.validate_actual_ng_producer(bundle, parser)
        else:
            require(child == "numeric", "Unexpected actual-history original")
            result = authority.validate_actual_numeric_producer(bundle, parser)
        report, acceptance, intake, ledger = result
        branches[child] = {"prefix": prefix, "payload": bundle["payload"],
                           "binding": bundle["binding"], "bundle": bundle,
                           "report": report, "acceptance": acceptance,
                           "intake": intake, "ledger": ledger}
    require(set(branches) == {"prefix98", "ng333", "numeric"}, "Whole original history is required")
    return {"branches": branches}


def read_original_producer(tag, directory, root, authorities, parser, state):
    if tag == "centralone":
        return read_centralone_original(directory, root, authorities, state)
    spec, metadata = PRODUCERS[tag], producer_metadata(tag)
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw, metadata["binding_pin"], "Original " + tag + " binding")
    binding = parse_json(raw, "Original " + tag + " binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Original whole archive identity/completeness differs: " + tag)
    payload = {"artifact-bindings.json": raw}
    state["used_original_files"][tag]["artifact-bindings.json"] = record(raw)
    for name, identity in sorted(binding["files"].items()):
        require(name != "artifact-bindings.json", "Self-referential original binding")
        data = regular_bytes(directory, name)
        check_record(data, identity, "Original " + tag + " member " + name)
        payload[name] = data
        state["used_original_files"][tag][name] = record(data)
    for name, pin in spec["raw_receipt_pins"].items():
        check_record(payload[name], pin, "Original exact raw receipt: " + tag + "/" + name)
    for name, pin in {**spec["fixed_files"], **spec["additional_fixed_files"]}.items():
        require(git_blob(payload[name]) == pin, "Original fixed wrapper differs: " + tag + "/" + name)
    nested = original_nested_bundle(tag, directory, authorities, parser)
    groups = [(nested["prefix"], nested["payload"]), (nested["failed_prefix"], nested["failed"])] \
        if tag == "uniform" else [(row["prefix"], row["payload"]) for row in nested["branches"].values()]
    for prefix, original in groups:
        require({name for name in payload if name.startswith(prefix)}
                == {prefix + name for name in original},
                "Nested original has extra or missing bound members: " + tag + "/" + prefix)
        for name, data in original.items():
            require(payload[prefix + name] == data,
                    "Outer original lost nested authenticated bytes: " + tag + "/" + prefix + name)
    for name in CONTROLS:
        require(regular_bytes(root, name) == payload[name],
                "Original/current canonical control differs: " + tag + "/" + name)
    bundle = {"payload": payload, "binding": binding, "nested": nested}
    authorities.setdefault("_validated_original_bundles", {})[tag] = bundle
    return bundle


def validate_original_common(tag, bundle, parser):
    spec, metadata = PRODUCERS[tag], producer_metadata(tag)
    payload = bundle["payload"]
    modules, old_modules = spec["modules"], spec["old_modules"]
    report = parse_json(payload[spec["report"]], "Original complete report: " + tag)
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(modules)
            and report["requested_audit_projects"] == [spec["project"]]
            and report["phases"]["build"]["selected_module_count"] == 2
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 2,
            "Original complete2/2/2 canonical scope differs: " + tag)
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 2
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == spec["keys"],
            "Original first SAME-object replay coverage differs: " + tag)
    audit = report["endpoint_audits"][spec["project"]]
    require(audit["requested"] == spec["audits"]
            and set(audit["observed_axioms"]) == set(spec["audits"]),
            "Original ordered whole audits differ: " + tag)
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) <= AXIOMS,
                "Original endpoint has a nonstandard axiom: " + tag)
    acceptance = parse_json(payload[spec["acceptance"]], "Original raw acceptance: " + tag)
    intake = parse_json(payload[spec["intake"]], "Original raw intake: " + tag)
    manifest_name = spec["packet"] + "/candidate-inputs.json"
    manifest = parse_json(payload[manifest_name], "Original manifest: " + tag)
    ledger = parse_json(payload[LEDGER], "Original genuine ledger: " + tag)
    fresh_names = {name for m in modules for name in build_paths(m)}
    old_names = {name for m in old_modules for name in build_paths(m)}
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["fresh_modules"] == modules
            and acceptance["fresh_replay_keys"] == spec["keys"]
            and acceptance["audited_endpoints"] == spec["audits"]
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_dependency_product_count"] == len(old_names)
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["fresh_build_products"] == {name: record(payload[name]) for name in fresh_names}
            and acceptance["provenance_only_modules"] == spec["old_provenance"],
            "Original complete acceptance differs: " + tag)
    require(intake["status"] == spec["success"]
            and intake["carrier_commit"] == metadata["source_commit"]
            and intake["candidate_base_commit"] == metadata["base_commit"]
            and intake["candidate_manifest"] == record(payload[manifest_name])
            and intake["target_modules"] == modules and intake["requested_new_audits"] == spec["audits"]
            and intake["accepted_module_keys"] == spec["old_keys"]
            and intake["target_ledger_entry_absent"] is True
            and set(intake["target_products_absent"]) == fresh_names and len(fresh_names) == 14
            and intake["provenance_only_modules"] == spec["old_provenance"]
            and set(intake["installed_original_files"]) == old_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and set(intake["installed_dependency_fingerprints"]) == old_names,
            "Original first-build restoration receipt differs: " + tag)
    for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                    "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[counter] == 0, "Original intake counter differs: " + tag + "/" + counter)
    for name in old_names:
        check_record(payload[name], intake["installed_original_files"][name],
                     "Original installed product: " + tag + "/" + name)
        check_record(payload[name], intake["installed_dependency_fingerprints"][name],
                     "Original fingerprint byte identity: " + tag + "/" + name)
    require(manifest["base_commit"] == metadata["base_commit"]
            and manifest["restorer_source_git_blob"] == spec["fixed_files"][spec["packet"] + "/restore_inputs.py"]
            and manifest["registry_key"] == spec["project"]
            and manifest["registry_path"] == "lean/registry.d/" + spec["project"] + ".json"
            and manifest["workflow_path"] == spec["workflow"] and manifest["endpoints"] == spec["audits"]
            and manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 2
            and manifest["expected_audited_endpoints"] == 2
            and manifest["expected_imported_project_modules"] == len(spec["old_imported_modules"])
            and manifest["accepted_dependencies"] == spec["old_keys"]
            and manifest["ownership_file_blobs"] == spec["old_owner_pins"]
            and set(manifest["ownership_files"]) == set(spec["old_owner_pins"])
            and manifest["provenance_only_modules"] == spec["old_provenance"],
            "Original manifest source/scope/ownership differs: " + tag)
    require(manifest["targets"] == [{
        "module": m, "source_path": source_path(m), "source_git_blob": spec["blobs"][m],
        "source_checkpoint_path": spec["source_checkpoints"][m],
        "imports": spec["imports"][m], "endpoints": spec["endpoints"][m],
    } for m in modules], "Original target source/type bindings differ: " + tag)
    registry = parse_json(payload[manifest["registry_path"]], "Original registry: " + tag)
    require(list(registry) == [spec["project"]], "Original registry owner differs")
    entry = registry[spec["project"]]
    require(entry["roots"] == entry["modules"] == modules and entry["endpoints"] == spec["audits"]
            and entry["endpoint_modules"] == {e: m for m in modules for e in spec["endpoints"][m]},
            "Original registry endpoint ownership differs: " + tag)
    for name, pin in spec["old_owner_pins"].items():
        require(git_blob(payload[name]) == pin, "Original retained ownership changed: " + name)
    identities = {}
    for m in old_modules:
        source = payload[source_path(m)]
        key = replay_key(payload[object_stem(m) + ".olean"], payload[object_stem(m) + ".trace"])
        require(git_blob(source) == spec["old_blobs"][m]
                and parser.imports(source.decode()) == spec["old_imports"][m]
                and key == spec["old_keys"][m], "Original old source/object/import differs: " + m)
        if m in spec["old_imported_modules"]:
            require(report["source_modules_sha256"][m] == sha(source),
                    "Original actual imported-source report differs: " + m)
        identities[m] = {"source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8}
        if tag == "history":
            identities[m]["donor"] = manifest["dependency_donors"][m]
        require(m not in ledger or ledger[m] == key, "Original partial ledger conflicts: " + m)
    require(acceptance["dependency_identities_unchanged"] == identities,
            "Original complete accepted-input identity receipts differ: " + tag)
    for m in modules:
        source = payload[source_path(m)]
        require(git_blob(source) == spec["blobs"][m]
                and parser.imports(source.decode()) == spec["imports"][m]
                and source == payload[spec["source_checkpoints"][m]]
                and report["source_modules_sha256"][m] == sha(source)
                and declared_audits(m, source) == spec["endpoints"][m]
                and replay_key(payload[object_stem(m) + ".olean"], payload[object_stem(m) + ".trace"])
                    == spec["keys"][m] == ledger[m],
                "Original fresh source/object/trace/full-audit identity differs: " + m)
    for name, identity in intake["protected_checkout_files"].items():
        if name in payload:
            check_record(payload[name], identity, "Original protected checkout: " + tag + "/" + name)
    require(isinstance(payload[spec["log"]], bytes) and payload[spec["log"]],
            "Original canonical verification log is absent")
    return report, acceptance, intake, ledger, manifest


def validate_uniform_original(bundle, authorities, parser):
    tag, authority, pending = "uniform", authorities["uniform"], authorities["pending"]
    spec, metadata = PRODUCERS[tag], producer_metadata(tag)
    payload, nested = bundle["payload"], bundle["nested"]
    report, acceptance, intake, ledger, manifest = validate_original_common(tag, bundle, parser)
    previous, bc77 = nested["intake"], nested["payload"]
    old_ledger = nested["ledger"]
    old_names = {name for m in spec["old_modules"] for name in build_paths(m)}
    fresh_names = {name for m in spec["modules"] for name in build_paths(m)}
    expected_live = {"donor": "bc77", "path": LEDGER, **record(bc77[LEDGER]), "entries_synthesized": 0}
    expected_imported = {m: spec["old_keys"][m] for m in spec["old_imported_modules"]}
    require(intake["producer"] == acceptance["original_bc77_producer"] == authority.bc77_producer_receipt()
            and intake["original_nine15_control_producer"]
                == acceptance["original_nine15_control_producer"] == previous["producer"],
            "Uniform original lost complete bc77/Nine15 authority")
    fields = (
        "original_zero_control_producer", "original_exit_producer", "original_sixth_producer",
        "original_continuation_producer", "original_profiles_producer",
        "original_ng_history_producer", "original_control_producer", "original_growth_producer",
        "original_neighbour_producer", "original_early_acceptance_authorities",
        "original_foundation_authority")
    for name in fields:
        require(intake[name] == acceptance[name] == previous[name],
                "Uniform original lost nested authority: " + name)
    require(intake["original_bindings"] == {
                name: record(bc77[path]) for name, path in authority.UNIFORM_ORIGINAL_BINDING_PATHS.items()}
            and intake["acceptance_authorities"] == authority.UNIFORM_AUTHORITY_PATHS
            and intake["used_original_files"] == {name: record(data) for name, data in bc77.items()}
            and intake["dependency_original_files"] == {
                m: {name: authority.uniform_input_path(m, name)
                    for name in [source_path(m), *build_paths(m)]} for m in spec["old_modules"]}
            and intake["dependency_donors"] == manifest["dependency_donors"]
                == {m: "bc77" for m in spec["old_modules"]}
            and intake["imported_module_keys"] == acceptance["imported_module_keys"]
                == manifest["imported_dependencies"] == expected_imported
            and manifest["expected_restored_project_modules"] == 13
            and manifest["donors"] == [authority.bc77_producer_metadata()]
            and manifest["live_ledger_donor"] == "bc77",
            "Uniform original complete inherited source/receipt maps differ")
    require(intake["live_ledger"] == acceptance["original_live_ledger"] == expected_live
            and intake["installed_original_files"][LEDGER] == record(bc77[LEDGER])
            and intake["absent_accepted_ledger_keys"] == acceptance["absent_accepted_ledger_keys"]
                == manifest["absent_accepted_ledger_keys"] == [FOUNDATION]
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and FOUNDATION not in old_ledger and FOUNDATION not in ledger
            and all(m not in old_ledger for m in spec["modules"])
            and ledger == {**old_ledger, **spec["keys"]},
            "Uniform original genuine5645-to5937 ledger lineage differs")
    for name in [*CONTROLS, *spec["old_owner_pins"],
                 *[source_path(m) for m in spec["old_modules"]], *old_names]:
        require(payload[name] == bc77[name], "Uniform original changed an accepted input: " + name)
    require(acceptance["explicit_argument_counts"] == authority.UNIFORM_EXPLICIT_ARGUMENTS
            and acceptance["public_result_types"] == authority.UNIFORM_RESULT_TYPES
            and acceptance["complete_source_public_types"] == authority.UNIFORM_PUBLIC_TYPES,
            "Original full23/26 theorem contract differs")
    for module in spec["modules"]:
        authority.require_uniform_audit_contract(manifest, module, payload[source_path(module)])

    failed, failed_state = nested["failed"], nested["failed_authentication"]
    prepare_name = spec["runtime"] + "-pending-core-prepare.json"
    admit_name = spec["runtime"] + "-pending-core-admit.json"
    prepare_raw, admit_raw = payload[prepare_name], payload[admit_name]
    prepare = parse_json(prepare_raw, "Original completed core preparation")
    admit = parse_json(admit_raw, "Original completed core admission")
    for receipt, mode, status in ((prepare, "prepare", pending.PREPARED), (admit, "admit", pending.ADMITTED)):
        require(receipt["schema"] == pending.SCHEMA and receipt["mode"] == mode
                and receipt["status"] == status and receipt["carrier_commit"] == metadata["source_commit"]
                and receipt["candidate_base_commit"] == metadata["base_commit"]
                and receipt["candidate_manifest"] == record(payload[spec["packet"] + "/candidate-inputs.json"])
                and receipt["helper_git_blob"] == APPLICATION_AUTHORITY_HELPERS["pending"]["git_blob"]
                and receipt["authority_git_blob"] == pending.AUTHORITY_GIT
                and receipt["current_source_git_blobs"] == spec["blobs"]
                and receipt["original_producer"] == pending.ORIGINAL
                and receipt["original_binding"] == record(failed["artifact-bindings.json"])
                and receipt["accepted_before_replay"] is False,
                "Original compiled-core receipt identity differs: " + mode)
        for counter in ("source_writes", "ledger_writes", "compiler_invocations",
                        "kernel_replay_invocations", "new_acceptance_keys_synthesized"):
            require(receipt[counter] == 0, "Original compiled-core action counter differs")
    require(prepare["original_donor_directory"] == admit["original_donor_directory"]
            and Path(prepare["original_donor_directory"]).name == spec["runtime"] + "-pending-original"
            and Path(prepare["staged_donor_directory"]).name == spec["runtime"] + "-donor"
            and prepare["authenticated_original_member_count"] == len(failed) == 1730
            and prepare["staged_original_member_count"] == len(bc77) == 1512
            and prepare["used_original_files"] == failed_state["used_original_files"]
            and prepare["staged_original_files"] == intake["used_original_files"]
            and prepare["pending_first_replay_key"] is None
            and prepare["original_pending_product_identities"]
                == failed_state["original_pending_product_identities"]
            and prepare["original_failure_report"] == failed_state["original_failure_report"]
            and prepare["original_live_ledger"] == failed_state["original_live_ledger"] == record(bc77[LEDGER])
            and prepare["nested_original_binding"] == failed_state["nested_original_binding"]
                == record(bc77["artifact-bindings.json"]),
            "Original complete preparation/failed-original chain differs")
    require(admit["prepare_receipt"] == record(prepare_raw)
            and admit["accepted_import_intake"] == record(payload[spec["intake"]])
            and admit["original_failure_report"] == prepare["original_failure_report"]
            and admit["original_live_ledger"] == prepare["original_live_ledger"]
            and admit["nested_original_binding"] == prepare["nested_original_binding"]
            and admit["pending_core_source_git_blob"] == pending.CORE_SOURCE
            and admit["original_accepted_product_count"] == 91
            and set(admit["destinations_absent_before_copy"]) == fresh_names
            and set(admit["bridge_products_still_absent"]) == set(pending.BRIDGE_PRODUCTS)
            and set(admit["installed_pending_files"]) == set(pending.CORE_PRODUCTS)
            and len(admit["installed_pending_files"]) == 7
            and admit["original_pending_product_identities"] == prepare["original_pending_product_identities"],
            "Original admitted core product scope differs")
    for name in pending.CORE_PRODUCTS:
        require(payload[name] == failed[name]
                and admit["original_pending_product_identities"][name] == record(failed[name]),
                "Original accepted core bytes differ from their actual compilation: " + name)
        fingerprint = admit["installed_pending_files"][name]
        require(set(fingerprint) == {"bytes", "sha256", "inode", "device", "size", "mtime_ns", "ctime_ns"}
                and all(type(fingerprint[k]) is int for k in ("bytes", "inode", "device", "size", "mtime_ns", "ctime_ns")),
                "Original full integer fingerprint is incomplete")
        check_record(payload[name], fingerprint, "Original seven-core fingerprint bytes")
    for name, identity in admit["used_original_files"].items():
        require(name in failed and record(failed[name]) == identity, "Original admission used-file identity differs")
    core_key = spec["keys"][pending.CORE_MODULE]
    require(admit["pending_first_replay_key"] == core_key
            and acceptance["new_compilation_modules"] == [pending.BRIDGE_MODULE]
            and acceptance["original_compiled_core_reused"] == pending.CORE_MODULE
            and acceptance["original_pending_core_producer"] == pending.ORIGINAL
            and acceptance["original_pending_core_binding"] == record(failed["artifact-bindings.json"])
            and acceptance["pending_core_prepare_receipt"] == record(prepare_raw)
            and acceptance["pending_core_admit_receipt"] == record(admit_raw)
            and acceptance["original_pending_core_products"] == admit["original_pending_product_identities"]
            and acceptance["original_pending_core_product_fingerprints"] == admit["installed_pending_files"]
            and acceptance["original_pending_core_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["original_pending_core_product_count"] == 7
            and acceptance["pending_core_first_official_replay_key"] == core_key
            and acceptance["pending_core_build_log_lines"] == [],
            "Original FIRST official core acceptance/preservation differs")
    log = payload[spec["log"]].decode()
    def builds(module):
        return [line for line in log.splitlines()
                if re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line)
                and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
    bridge_lines = builds(pending.BRIDGE_MODULE)
    require(builds(pending.CORE_MODULE) == [] and len(bridge_lines) == 1
            and "Built " in bridge_lines[0] and acceptance["new_bridge_build_log_lines"] == bridge_lines,
            "Original core-reuse/bridge-only compilation history differs")
    authorities_map = {
        m: {"donor": tag, "path": "original/bc77/" + authority.UNIFORM_AUTHORITY_PATHS[m]}
        for m in spec["old_modules"]}
    authorities_map.update({m: {"donor": tag, "path": spec["report"]} for m in spec["modules"]})
    history = {
        "accepted_producer": producer_receipt(tag),
        "intake_history": {name: intake[name] for name in ("producer", "original_nine15_control_producer", *fields)},
        "acceptance_history": {name: value for name, value in acceptance.items()
                               if name.startswith("original_") or name.startswith("pending_core_")},
        "original_binding_history": intake["original_bindings"],
        "original_live_ledger": intake["live_ledger"],
        "compiled_core_preparation": prepare, "compiled_core_admission": admit,
        "complete_failed_original_binding": failed_state["original_binding"],
    }
    require(history == producer_history(tag, intake, acceptance, payload),
            "Complete original history projection differs")
    return {"report": report, "acceptance": acceptance, "intake": intake, "ledger": ledger,
            "authorities": authorities_map, "history": history}


def validate_history_original(bundle, authorities, parser):
    tag, authority = "history", authorities["history"]
    spec, metadata = PRODUCERS[tag], producer_metadata(tag)
    payload, branches = bundle["payload"], bundle["nested"]["branches"]
    report, acceptance, intake, ledger, manifest = validate_original_common(tag, bundle, parser)
    tags = authority.ACTUAL_PRODUCER_TAGS
    producer_receipts = {child: authority.actual_producer_receipt(child) for child in tags}
    histories = {child: authority.actual_producer_history(child, branches[child]["intake"]) for child in tags}
    bindings = {child: record(branches[child]["payload"]["artifact-bindings.json"]) for child in tags}
    preserved = {child: {"path": LEDGER, **record(branches[child]["payload"][LEDGER]),
                         "installed_live": child == "prefix98"} for child in tags}
    require(intake["producers"] == acceptance["original_producers"] == producer_receipts
            and intake["producer_authority_histories"] == acceptance["original_producer_authority_histories"]
                == histories
            and intake["original_bindings"] == bindings
            and intake["preserved_original_ledgers"] == acceptance["preserved_original_ledgers"] == preserved
            and intake["used_original_files"] == {
                child: {name: record(data) for name, data in branches[child]["payload"].items()} for child in tags}
            and intake["dependency_donors"] == manifest["dependency_donors"] == authority.ACTUAL_MODULE_DONORS
            and manifest["donors"] == [authority.actual_donor_metadata(child) for child in tags]
            and manifest["authority_helpers"] == {
                authority.ACTUAL_PREFIX_AUTHORITY_FILE: authority.ACTUAL_PREFIX_AUTHORITY_BLOB},
            "Original actual-history complete three-producer receipt chain differs")
    require(intake["dependency_original_files"] == {
                m: {name: authority.actual_input_path(m, name)
                    for name in [source_path(m), *build_paths(m)]} for m in spec["old_modules"]},
            "Original actual-history input paths differ")
    for m in spec["old_modules"]:
        child = authority.ACTUAL_MODULE_DONORS[m]
        for name in [source_path(m), *build_paths(m)]:
            require(payload[name] == branches[child]["payload"][name],
                    "Original actual history changed selected predecessor bytes: " + m)
    for child in tags:
        for name in CONTROLS:
            require(payload[name] == branches[child]["payload"][name],
                    "Original actual-history canonical controls differ")
    foundation_files = {}
    for name in [source_path(FOUNDATION), *build_paths(FOUNDATION)]:
        data = branches["prefix98"]["payload"][name]
        require(all(branches[child]["payload"][name] == data for child in tags),
                "Original three-way Foundation identity differs")
        foundation_files[name] = record(data)
    shared = {FOUNDATION: {"donors": tags, "files": foundation_files}}
    require(intake["shared_original_source_product_sets"] == acceptance["original_shared_source_product_sets"] == shared,
            "Original complete shared Foundation receipt differs")
    original_raw = branches["prefix98"]["payload"][LEDGER]
    original_ledger = branches["prefix98"]["ledger"]
    expected_live = {"donor": "prefix98", "path": LEDGER, **record(original_raw), "entries_synthesized": 0}
    require(intake["live_ledger"] == expected_live
            and intake["installed_original_files"][LEDGER] == record(original_raw)
            and acceptance["live_ledger_donor"] == manifest["live_ledger_donor"] == "prefix98"
            and intake["absent_accepted_ledger_keys"] == acceptance["absent_accepted_ledger_keys"]
                == manifest["absent_accepted_ledger_keys"] == authority.ACTUAL_ABSENT_IMPORTS
            and intake["foundation_entry_present_in_original_ledger"] is False
            and acceptance["foundation_entry_present_in_original_ledger"] is False
            and FOUNDATION not in original_ledger and FOUNDATION not in ledger
            and all(m not in original_ledger for m in spec["modules"])
            and ledger == {**original_ledger, **spec["keys"]}
            and all(m not in ledger for m in authority.ACTUAL_ABSENT_IMPORTS),
            "Original genuine3608-to3888 partial ledger lineage differs")
    authorities_map = {
        m: dict(APPLICATION_ACCEPTANCE_AUTHORITIES[m]) for m in APPLICATION_ACCEPTED_MODULES
        if APPLICATION_MODULE_DONORS[m] == "history"}
    history = {
        "accepted_producer": producer_receipt(tag),
        "original_producers": producer_receipts, "producer_authority_histories": histories,
        "original_bindings": bindings, "preserved_original_ledgers": preserved,
        "shared_original_source_product_sets": shared,
        "original_live_ledger": intake["live_ledger"],
        "original_dependency_donors": intake["dependency_donors"],
        "original_absent_accepted_ledger_keys": intake["absent_accepted_ledger_keys"],
    }
    require(history == producer_history(tag, intake, acceptance, payload),
            "Complete original history projection differs")
    return {"report": report, "acceptance": acceptance, "intake": intake, "ledger": ledger,
            "authorities": authorities_map, "history": history}


def validate_original_producer(tag, bundle, authorities, parser):
    if tag == "centralone":
        return validate_centralone_original(bundle, authorities, parser)
    if tag == "uniform":
        result = validate_uniform_original(bundle, authorities, parser)
    else:
        require(tag == "history", "Unknown original producer")
        result = validate_history_original(bundle, authorities, parser)
    authorities.setdefault("_validated_original_results", {})[tag] = result
    return result


def observed_ledger_membership(ledger):
    require(isinstance(ledger, dict), "Original replay ledger is not an object")
    result = {}
    for module in APPLICATION_ACCEPTED_MODULES:
        present = module in ledger
        require(not present or ledger[module] == APPLICATION_ACCEPTED_KEYS[module],
                "Original genuine ledger conflicts with accepted key: " + module)
        result[module] = {"present": present, "accepted_key": APPLICATION_ACCEPTED_KEYS[module]}
    for module in APPLICATION_KNOWN_ABSENT_KEYS:
        require(module not in ledger, "A proved-absent key was inserted into the original ledger")
    return result


def validate_selected_inputs(bundles, results, parser):
    selected = {}
    for module in APPLICATION_ACCEPTED_MODULES:
        tag = APPLICATION_MODULE_DONORS[module]
        payload = bundles[tag]["payload"]
        authority = results[tag]["authorities"][module]
        require(authority == APPLICATION_ACCEPTANCE_AUTHORITIES[module],
                "Selected original accepted authority path differs: " + module)
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"], payload[object_stem(module) + ".trace"])
        require(git_blob(source) == APPLICATION_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == APPLICATION_ACCEPTED_IMPORTS[module]
                and key == APPLICATION_ACCEPTED_KEYS[module],
                "Selected accepted source/object/trace/import identity differs: " + module)
        original_report = parse_json(payload[authority["path"]], "Original accepted source report: " + module)
        require(original_report["status"] == "passed"
                and original_report["source_modules_sha256"][module] == sha(source)
                and original_report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key,
                "Selected original report does not accept the exact source/object pair: " + module)
        selected[module] = {name: payload[name] for name in [source_path(module), *build_paths(module)]}
    for module in APPLICATION_ACCEPTED_MODULES:
        for name, data in selected[module].items():
            require(data == bundles["centralone"]["payload"][name],
                    "Accepted current complete archive differs from selected historical bytes: " + name)
            check_record(data, bundles["centralone"]["binding"]["files"][name],
                         "Current complete archive selected member: " + name)
    for module in APPLICATION_SHARED_MODULES:
        for name in [source_path(module), *build_paths(module)]:
            left, right = bundles["uniform"]["payload"][name], bundles["history"]["payload"][name]
            require(left == right, "Original donors disagree on shared source/product: " + name)
            for tag, data in (("uniform", left), ("history", right), ("centralone", left)):
                check_record(data, bundles[tag]["binding"]["files"][name], "Shared original bound member: " + name)
    return selected



def require_centralone_producer_pins():
    spec = CENTRALONE_PRODUCER
    metadata = spec["metadata"]
    require(PRODUCER_TAGS == ["uniform", "history", "centralone"]
            and PRODUCERS["centralone"] == spec
            and metadata["tag"] == "centralone" and metadata["run_attempt"] == 1
            and metadata["expected_fresh_modules"] == 4
            and metadata["expected_fresh_replays"] == metadata["expected_prior_replays"] == 2
            and metadata["expected_audited_endpoints"] == 4
            and metadata["source_git_blobs"] == spec["blobs"]
            and metadata["accepted_replay_keys"] == spec["keys"]
            and metadata["prior_accepted_replay_keys"] == spec["prior_keys"]
            and metadata["new_first_replay_keys"] == spec["new_keys"],
            "Accepted central-one producer scope differs")
    require(len(spec["modules"]) == len(spec["audits"]) == 4
            and len(spec["prior_keys"]) == len(spec["new_keys"]) == 2
            and set(spec["prior_keys"]).isdisjoint(spec["new_keys"])
            and {**spec["prior_keys"], **spec["new_keys"]} == spec["keys"]
            and set(spec["modules"]) == set(spec["blobs"]) == set(spec["keys"])
            and len(spec["old_modules"]) == 30 and len(spec["old_imported_modules"]) == 22
            and len(spec["old_owner_pins"]) == 20
            and len(spec["fixed_files"]) == len(spec["raw_receipt_pins"]) == 7,
            "Accepted central-one maps differ")
    require(set(spec["old_modules"]).isdisjoint(spec["modules"])
            and set(spec["old_modules"]) | set(spec["modules"])
                == set(APPLICATION_ACCEPTED_MODULES)
            and all(APPLICATION_MODULE_DONORS[m] in ("uniform", "history")
                    for m in spec["old_modules"])
            and all(APPLICATION_MODULE_DONORS[m] == "centralone"
                    and APPLICATION_ACCEPTED_KEYS[m] == spec["keys"][m]
                    and APPLICATION_ACCEPTED_SOURCE_BLOBS[m] == spec["blobs"][m]
                    and APPLICATION_ACCEPTED_IMPORTS[m] == spec["imports"][m]
                    for m in spec["modules"]),
            "Selected old30 and accepted current4 differ")
    for field in ("source_commit", "source_tree", "base_commit"):
        require(isinstance(metadata[field], str)
                and re.fullmatch(r"[0-9a-f]{40}", metadata[field]),
                "Unresolved central-one source identity")
    for field in ("id", "run_id", "job_id", "run_attempt", "zip_bytes", "binding_count"):
        require(type(metadata[field]) is int and metadata[field] > 0,
                "Unresolved central-one numeric identity")
    require(re.fullmatch(r"[0-9a-f]{64}", metadata["sha256"])
            and metadata["name"] == spec["runtime"] + "-evidence-"
                + str(metadata["run_id"]) + "-1",
            "Central-one original artifact identity differs")
    for name, pin in spec["raw_receipt_pins"].items():
        require(set(pin) == {"bytes", "sha256"} and type(pin["bytes"]) is int
                and pin["bytes"] > 0 and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                and re.fullmatch(r"[0-9a-f]{40}", spec["raw_receipt_git_blobs"][name]),
                "Unresolved central-one raw receipt")
    for pin in [*spec["blobs"].values(), *spec["fixed_files"].values(),
                *spec["additional_fixed_files"].values()]:
        require(re.fullmatch(r"[0-9a-f]{40}", pin), "Unresolved central-one fixed source")
    for key in spec["keys"].values():
        require(re.fullmatch(r"[0-9a-f]{64}", key), "Unresolved central-one accepted key")


def read_centralone_original(directory, root, authorities, state):
    spec, metadata = CENTRALONE_PRODUCER, producer_metadata("centralone")
    old_bundles = authorities.get("_validated_original_bundles", {})
    old_results = authorities.get("_validated_original_results", {})
    require(set(old_bundles) == set(old_results) == {"uniform", "history"},
            "Validate the two exact nested originals before central-one")
    raw = regular_bytes(directory, "artifact-bindings.json")
    check_record(raw, metadata["binding_pin"], "Accepted central-one raw binding")
    require(git_blob(raw) == spec["raw_receipt_git_blobs"]["artifact-bindings.json"],
            "Accepted central-one raw binding Git differs")
    binding = parse_json(raw, "Accepted central-one raw binding")
    require(binding["source_commit"] == metadata["source_commit"]
            and str(binding["run_id"]) == str(metadata["run_id"])
            and str(binding["run_attempt"]) == str(metadata["run_attempt"])
            and binding["missing"] == [] and binding.get("custody_errors", []) == []
            and isinstance(binding["files"], dict)
            and len(binding["files"]) == metadata["binding_count"],
            "Accepted central-one whole archive identity differs")
    payload = {"artifact-bindings.json": raw}
    state["used_original_files"]["centralone"]["artifact-bindings.json"] = record(raw)
    for name, pin in sorted(binding["files"].items()):
        require(isinstance(name, str) and name == Path(name).as_posix()
                and name != "artifact-bindings.json", "Invalid current original member")
        data = regular_bytes(directory, name)
        check_record(data, pin, "Accepted central-one member: " + name)
        payload[name] = data
        state["used_original_files"]["centralone"][name] = record(data)
    disk_members = set()
    for path in directory.rglob("*"):
        require(not path.is_symlink(), "Symlink in accepted central-one original")
        if path.is_file():
            disk_members.add(path.relative_to(directory).as_posix())
        else:
            require(path.is_dir(), "Special file in accepted central-one original")
    require(disk_members == set(payload), "Unbound or absent accepted central-one member")
    for name, pin in spec["raw_receipt_pins"].items():
        check_record(payload[name], pin, "Accepted central-one raw receipt: " + name)
        require(git_blob(payload[name]) == spec["raw_receipt_git_blobs"][name],
                "Accepted central-one raw receipt Git differs: " + name)
    for name, pin in {**spec["fixed_files"], **spec["additional_fixed_files"]}.items():
        require(git_blob(payload[name]) == pin,
                "Accepted central-one fixed wrapper differs: " + name)
    for name in CONTROLS:
        require(payload[name] == regular_bytes(root, name),
                "Accepted central-one/current canonical control differs: " + name)
    for tag in ("uniform", "history"):
        prefix = "original/" + tag + "/"
        old = old_bundles[tag]["payload"]
        require({name for name in payload if name.startswith(prefix)}
                == {prefix + name for name in old},
                "Accepted central-one lost a complete nested original: " + tag)
        for name, data in old.items():
            require(payload[prefix + name] == data,
                    "Accepted central-one changed nested bytes: " + tag + "/" + name)
    prefix = "original/resume/"
    failed = {name[len(prefix):]: data for name, data in payload.items() if name.startswith(prefix)}
    require("artifact-bindings.json" in failed, "Original compilation binding is absent")
    failed_binding = parse_json(failed["artifact-bindings.json"], "Original compilation binding")
    require(failed_binding["source_commit"] == CENTRALONE_FAILED["producer"]["source_commit"]
            and str(failed_binding["run_id"]) == str(CENTRALONE_FAILED["producer"]["run_id"])
            and str(failed_binding["run_attempt"]) == "1"
            and failed_binding["missing"] == [spec["acceptance"]]
            and failed_binding.get("custody_errors", []) == []
            and len(failed_binding["files"]) == CENTRALONE_FAILED["binding_count"]
            and set(failed) == set(failed_binding["files"]) | {"artifact-bindings.json"},
            "Original compiled4 archive completeness differs")
    for name, pin in failed_binding["files"].items():
        require(name != "artifact-bindings.json" and name not in failed_binding["missing"],
                "Invalid original compilation member")
        check_record(failed[name], pin, "Archived original compilation member: " + name)
    for name, pin in CENTRALONE_FAILED["rawpins"].items():
        check_record(failed[name], pin, "Archived original compilation raw receipt: " + name)
        require(git_blob(failed[name]) == pin["computed_git_blob"],
                "Archived original compilation raw Git differs: " + name)
    for tag in ("uniform", "history"):
        nested_prefix = "original/" + tag + "/"
        old = old_bundles[tag]["payload"]
        require({name for name in failed if name.startswith(nested_prefix)}
                == {nested_prefix + name for name in old},
                "Original compilation lost an entire accepted donor: " + tag)
        for name, data in old.items():
            require(failed[nested_prefix + name] == data,
                    "Original compilation nested accepted bytes differ: " + tag + "/" + name)
    bundle = {"payload": payload, "binding": binding,
              "nested": {"originals": old_bundles, "results": old_results,
                         "resume": failed, "resume_binding": failed_binding}}
    return bundle


def validate_centralone_manifest(payload, base):
    spec = CENTRALONE_PRODUCER
    name = spec["packet"] + "/candidate-inputs.json"
    manifest = parse_json(payload[name], "Accepted central-one exact manifest")
    old = spec["old_modules"]
    expected = {
        "base_commit": base,
        "targets": [{
            "module": m, "source_path": source_path(m), "source_git_blob": spec["blobs"][m],
            "source_checkpoint_path": spec["source_checkpoints"][m],
            "imports": spec["imports"][m], "endpoints": spec["endpoints"][m],
        } for m in spec["modules"]],
        "registry_path": "lean/registry.d/" + spec["project"] + ".json",
        "registry_key": spec["project"], "workflow_path": spec["workflow"],
        "endpoints": spec["audits"], "audit_explicit_argument_counts": spec["argument_counts"],
        "audit_public_types": spec["public_types"], "audit_result_types": spec["result_types"],
        "source_audit_declarations": spec["source_audits"],
        "allowed_standard_imports": ["Std", "Lean"],
        "fresh_module_dependencies": {
            m: [n for n in spec["imports"][m] if n in spec["modules"]] for m in spec["modules"]},
        "expected_fresh_modules": 4, "expected_fresh_replays": 4,
        "expected_audited_endpoints": 4, "expected_imported_project_modules": 22,
        "expected_restored_project_modules": 30, "expected_original_product_count": 210,
        "expected_installed_file_count": 211,
        "accepted_dependencies": {m: APPLICATION_ACCEPTED_KEYS[m] for m in old},
        "imported_dependencies": {m: APPLICATION_ACCEPTED_KEYS[m] for m in spec["old_imported_modules"]},
        "dependency_donors": {m: APPLICATION_MODULE_DONORS[m] for m in old},
        "retained_not_imported_modules": spec["old_retained_modules"],
        "acceptance_authorities": {m: APPLICATION_ACCEPTANCE_AUTHORITIES[m] for m in old},
        "ownership_files": list(spec["old_owner_pins"]),
        "ownership_file_blobs": spec["old_owner_pins"],
        "ownership_file_donors": spec["old_owner_donors"],
        "support_file_blobs": dict(APPLICATION_SUPPORT_FILES),
        "authority_helper_blobs": {row["path"]: row["git_blob"]
                                   for row in spec["old_authority_helpers"].values()},
        "donors": [producer_metadata(tag) for tag in ("uniform", "history")],
        "live_ledger_donor": "uniform",
        "known_absent_accepted_ledger_keys": dict(APPLICATION_KNOWN_ABSENT_KEYS),
        "additional_ledger_membership": "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
        "provenance_only_modules": spec["old_provenance"],
        "resource_limits": {"restore_wall_seconds": 300, "native_wall_seconds": 900,
                            "native_cpu_seconds": 900, "virtual_memory_kib": 8388608,
                            "lean_num_threads": 1},
        "restorer_source_git_blob": spec["fixed_files"][spec["packet"] + "/restore_inputs.py"],
    }
    require(manifest == expected, "Complete original central-one manifest differs")
    registry_name = manifest["registry_path"]
    registry = parse_json(payload[registry_name], "Accepted central-one owner")
    require(list(registry) == [spec["project"]], "Accepted central-one owner changed")
    entry = registry[spec["project"]]
    require(entry["roots"] == entry["modules"] == spec["modules"]
            and entry["endpoints"] == spec["audits"]
            and entry["endpoint_modules"] == {
                e: m for m in spec["modules"] for e in spec["endpoints"][m]},
            "Accepted central-one ordered registry/audits differ")
    require(payload[registry_name] == payload[spec["packet"] + "/registry.json"],
            "Accepted central-one registry copies differ")
    workflow_paths = (spec["workflow"], spec["packet"] + "/workflow.yml")
    if base == spec["metadata"]["base_commit"]:
        workflow_pins = {
            spec["workflow"]: spec["additional_fixed_files"][spec["workflow"]],
            spec["packet"] + "/workflow.yml":
                spec["fixed_files"][spec["packet"] + "/workflow.yml"],
        }
    else:
        require(base == CENTRALONE_FAILED["producer"]["base_commit"],
                "Unknown central-one manifest producer base")
        workflow_pins = CENTRALONE_FAILED["workflow_git_blobs"]
    require(set(workflow_pins) == set(workflow_paths),
            "Original central-one workflow path coverage differs")
    for path in workflow_paths:
        require(git_blob(payload[path]) == workflow_pins[path],
                "Original central-one workflow source differs: " + path)
    return manifest


def validate_centralone_intake(payload, intake, source_commit, base_commit, old_bundles, old_results):
    spec = CENTRALONE_PRODUCER
    manifest_name = spec["packet"] + "/candidate-inputs.json"
    old_modules, fresh_modules = spec["old_modules"], spec["modules"]
    old_names = {name for m in old_modules for name in build_paths(m)}
    fresh_names = {name for m in fresh_modules for name in build_paths(m)}
    baseline = old_bundles["uniform"]["payload"][LEDGER]
    old_ledger = old_results["uniform"]["ledger"]
    keys = {m: APPLICATION_ACCEPTED_KEYS[m] for m in old_modules}
    imported = {m: keys[m] for m in spec["old_imported_modules"]}
    donors = {m: APPLICATION_MODULE_DONORS[m] for m in old_modules}
    authorities = {m: APPLICATION_ACCEPTANCE_AUTHORITIES[m] for m in old_modules}
    histories = {tag: old_results[tag]["history"] for tag in ("uniform", "history")}
    producers = {tag: producer_receipt(tag) for tag in ("uniform", "history")}
    bindings = {tag: record(old_bundles[tag]["payload"]["artifact-bindings.json"])
                for tag in ("uniform", "history")}
    raw_receipts = {
        tag: {name: record(old_bundles[tag]["payload"][name])
              for name in PRODUCERS[tag]["raw_receipt_pins"]}
        for tag in ("uniform", "history")}
    helpers = {
        tag: {"path": row["path"], "git_blob": row["git_blob"],
              **record(payload[row["path"]])}
        for tag, row in spec["old_authority_helpers"].items()}
    membership = {m: {"present": m in old_ledger, "accepted_key": keys[m]} for m in old_modules}
    require(all(m not in old_ledger or old_ledger[m] == keys[m] for m in old_modules),
            "Original selected accepted keys conflict with genuine5937 ledger")
    absent = [m for m in old_modules if not membership[m]["present"]]
    live = {"donor": "uniform", "path": LEDGER, **record(baseline), "entries_synthesized": 0}
    preserved = {
        tag: {"path": LEDGER, **record(old_bundles[tag]["payload"][LEDGER]),
              "installed_live": tag == "uniform"} for tag in ("uniform", "history")}
    shared = {
        m: {"donors": ["uniform", "history"], "files": {
            name: record(old_bundles["uniform"]["payload"][name])
            for name in [source_path(m), *build_paths(m)]}}
        for m in APPLICATION_SHARED_MODULES}
    require(intake["schema"] == "serotine90-nine-fifteen-central-one-ancestry-intake-v1"
            and intake["status"] == spec["success"]
            and intake["carrier_commit"] == source_commit
            and intake["candidate_base_commit"] == base_commit
            and intake["candidate_manifest"] == record(payload[manifest_name])
            and intake["target_modules"] == fresh_modules
            and intake["requested_new_audits"] == spec["audits"]
            and intake["explicit_endpoint_argument_counts"] == spec["argument_counts"]
            and intake["complete_source_public_types"] == spec["public_types"]
            and intake["public_result_types"] == spec["result_types"],
            "Original central-one complete restoration identity/type differs")
    expected_fields = {
        "accepted_module_keys": keys, "imported_module_keys": imported,
        "retained_not_imported_modules": spec["old_retained_modules"],
        "dependency_donors": donors, "acceptance_authorities": authorities,
        "producers": producers, "original_producer_histories": histories,
        "original_bindings": bindings, "original_raw_receipts": raw_receipts,
        "authority_helpers": helpers, "live_ledger": live,
        "known_absent_accepted_ledger_keys": dict(APPLICATION_KNOWN_ABSENT_KEYS),
        "observed_ledger_membership": membership, "absent_accepted_ledger_keys": absent,
        "separately_accepted_keys_absent_from_live_ledger": {m: keys[m] for m in absent},
        "shared_original_source_product_sets": shared, "preserved_original_ledgers": preserved,
        "provenance_only_modules": spec["old_provenance"],
        "dependency_original_files": {
            m: {name: name for name in [source_path(m), *build_paths(m)]} for m in old_modules},
        "used_original_files": {
            tag: {name: record(data) for name, data in old_bundles[tag]["payload"].items()}
            for tag in ("uniform", "history")},
    }
    for name, expected in expected_fields.items():
        require(intake[name] == expected, "Original central-one complete intake differs: " + name)
    require(len(old_names) == 210 and len(fresh_names) == 28
            and old_names.isdisjoint(fresh_names)
            and set(intake["installed_original_files"]) == old_names | {LEDGER}
            and intake["installed_original_files"] == intake["validated_install_plan"]
            and intake["installed_original_files"][LEDGER] == record(baseline)
            and set(intake["installed_dependency_fingerprints"]) == old_names
            and set(intake["target_products_absent"]) == fresh_names
            and len(intake["target_products_absent"]) == 28
            and intake["target_ledger_entry_absent"] is True
            and intake["foundation_entry_present_in_original_ledger"] is False
            and FOUNDATION not in old_ledger
            and all(m not in old_ledger for m in fresh_modules),
            "Original central-one210/28/5937 restoration coverage differs")
    for name in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                 "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[name] == 0, "Original central-one unauthorized action: " + name)
    for module in old_modules:
        donor = old_bundles[donors[module]]["payload"]
        for name in [source_path(module), *build_paths(module)]:
            require(payload[name] == donor[name], "Original accepted dependency changed: " + name)
        for name in build_paths(module):
            check_record(payload[name], intake["installed_original_files"][name],
                         "Original restored product: " + name)
            fingerprint = intake["installed_dependency_fingerprints"][name]
            check_record(payload[name], fingerprint, "Original210 fingerprint bytes: " + name)
            require(fingerprint["size"] == len(payload[name])
                    and all(type(fingerprint[k]) is int
                            for k in ("inode", "device", "size", "mtime_ns", "ctime_ns")),
                    "Original210 filesystem identity schema differs: " + name)
    for name, pin in spec["old_owner_pins"].items():
        require(git_blob(payload[name]) == pin
                and payload[name] == old_bundles[spec["old_owner_donors"][name]]["payload"][name],
                "Original retained20 ownership differs: " + name)
    for name, identity in intake["protected_checkout_files"].items():
        if name in payload:
            check_record(payload[name], identity, "Original protected source/control: " + name)
    for row in spec["old_authority_helpers"].values():
        require(git_blob(payload[row["path"]]) == row["git_blob"],
                "Original byte-exact historical helper differs")
    return expected_fields


def validate_centralone_compilation(bundle, intake, parser):
    spec, failed_spec = CENTRALONE_PRODUCER, CENTRALONE_FAILED
    payload, nested = bundle["payload"], bundle["nested"]
    failed, old_bundles, old_results = nested["resume"], nested["originals"], nested["results"]
    identity = failed_spec["producer"]
    validate_centralone_manifest(failed, identity["base_commit"])
    old_intake = parse_json(failed[spec["intake"]], "Original interrupted restoration")
    validate_centralone_intake(failed, old_intake, identity["source_commit"],
                              identity["base_commit"], old_bundles, old_results)
    changing = set(failed_spec["changing_intake_fields"])
    require({k: v for k, v in old_intake.items() if k not in changing}
            == {k: v for k, v in intake.items() if k not in changing},
            "Original current and interrupted restoration authority differs")
    baseline_raw = old_bundles["uniform"]["payload"][LEDGER]
    baseline = old_results["uniform"]["ledger"]
    partial_raw = failed[LEDGER]
    partial = parse_json(partial_raw, "Authenticated genuine6231 partial ledger")
    require(all(partial.get(m) == key for m, key in baseline.items()),
            "Original partial ledger changed an accepted key")
    delta = {m: key for m, key in partial.items() if m not in baseline}
    require(delta == spec["prior_keys"]
            and set(partial) == set(baseline) | set(delta)
            and all(m not in baseline for m in spec["modules"]),
            "Original partial ledger does not establish the exact genuine prior2")
    original_keys = {}
    products = {}
    for module in spec["modules"]:
        name = source_path(module)
        source = failed[name]
        require(source == payload[name] == failed[spec["source_checkpoints"][module]]
                == payload[spec["source_checkpoints"][module]]
                and git_blob(source) == spec["blobs"][module]
                and parser.imports(source.decode()) == spec["imports"][module]
                and declared_audits(module, source) == spec["source_audits"][module],
                "Original/current four source/checkpoint/import/audit identity differs: " + module)
        for endpoint in spec["endpoints"][module]:
            public_type = spec["public_types"][endpoint]
            require(source.decode().count(public_type) == 1
                    and public_type.rstrip().endswith(": False"),
                    "Original full central-one theorem was specialized: " + endpoint)
        original_keys[module] = replay_key(
            failed[object_stem(module) + ".olean"], failed[object_stem(module) + ".trace"])
        for name in build_paths(module):
            require(failed[name] == payload[name], "Original compiled product changed: " + name)
            products[name] = record(failed[name])
    require(original_keys == spec["keys"] and len(products) == 28,
            "Four original source/object/trace key sets differ")
    for name in [*CONTROLS, *spec["old_owner_pins"],
                 *[source_path(m) for m in spec["old_modules"]],
                 *[n for m in spec["old_modules"] for n in build_paths(m)]]:
        require(failed[name] == payload[name], "Original210 accepted custody changed: " + name)
    for name, digest in CONTROL_PINS.items():
        require(sha(failed[name]) == digest, "Original compilation control pin differs")
    require(failed["lean/lean-toolchain"].decode().strip() == TOOLCHAIN,
            "Original compilation toolchain differs")
    report = parse_json(failed[spec["report"]], "Original interrupted canonical report")
    phases = report["phases"]
    require(report["schema"] == 1 and report["status"] in ("incomplete", "failed")
            and report["source_commit"] == identity["source_commit"]
            and report["mode"] == "changed" and report["base"] == identity["base_commit"]
            and report["toolchain"] == TOOLCHAIN
            and report["verification_script_sha256"] == CONTROL_PINS["tools/verify.py"]
            and report["verification_support_sha256"]["lean_source.py"]
                == CONTROL_PINS["tools/lean_source.py"]
            and phases["rules"]["status"] == "passed" and phases["rules"].get("errors", []) == []
            and phases["build"] == {"status": "passed", "returncode": 0, "selected_module_count": 4}
            and set(phases).issubset({"rules", "build", "kernel_replay"})
            and report["requested_build_modules"] == sorted(spec["modules"])
            and report["requested_audit_projects"] == [spec["project"]]
            and not report.get("endpoint_audits"),
            "Original compiled4/interrupted replay receipt differs")
    for module in spec["modules"]:
        require(report["source_modules_sha256"][module] == sha(failed[source_path(module)]),
                "Original compiled source report differs: " + module)
    replay = phases.get("kernel_replay")
    if replay is not None:
        require(replay["module_count"] == 4 and replay["accepted_module_keys"] == delta
                and replay["incomplete_count"] == 2 and replay["status"] != "passed",
                "Original optional partial replay phase differs")
    wrappers = {
        spec["packet"] + "/" + n: git_blob(failed[spec["packet"] + "/" + n])
        for n in ("restore_inputs.py", "candidate-inputs.json", "preflight.py", "check_result.py",
                  "collect_evidence.py", "workflow.yml", "registry.json")}
    require(wrappers[spec["packet"] + "/restore_inputs.py"]
                == spec["fixed_files"][spec["packet"] + "/restore_inputs.py"]
            and failed[spec["packet"] + "/registry.json"]
                == payload[spec["packet"] + "/registry.json"],
            "Original compiler authority/owner differs")
    return {
        "original_producer": dict(identity), "original_receipt_pins": dict(failed_spec["rawpins"]),
        "original_binding": record(failed["artifact-bindings.json"]),
        "original_controller_git_blobs": wrappers, "original_source_git_blobs": spec["blobs"],
        "original_product_records": products, "original_module_keys": original_keys,
        "prior_accepted_module_keys": delta, "pending_module_keys": spec["new_keys"],
        "original_baseline_ledger": record(baseline_raw),
        "original_partial_ledger": record(partial_raw),
        "original_build_phase": phases["build"], "original_kernel_replay_phase": replay,
        "original_replay_provenance": {
            "evidence": "AUTHENTICATED_GENUINE_LEDGER_DELTA_AND_SAME_OLEAN_TRACE",
            "completed_count": 2, "remaining_count": 2, "complete_original_acceptance": False,
            "full_endpoint_audits_completed": 0},
        "authenticated_original_member_count": len(failed),
        "used_original_files": {name: record(data) for name, data in failed.items()},
    }


def validate_centralone_resume_receipts(payload, intake, compilation):
    spec = CENTRALONE_PRODUCER
    prepare = parse_json(payload[spec["prepare"]], "Original completed central-one preparation")
    admit = parse_json(payload[spec["admit"]], "Original completed central-one admission")
    context = {
        "carrier_commit": spec["metadata"]["source_commit"],
        "candidate_base_commit": spec["metadata"]["base_commit"],
        "candidate_manifest": record(payload[spec["packet"] + "/candidate-inputs.json"]),
        "helper_git_blob": CENTRALONE_FAILED["helper_git_blob"],
        "authority_git_blob": spec["fixed_files"][spec["packet"] + "/restore_inputs.py"],
        "current_source_git_blobs": spec["blobs"],
        "accepted_input_receipt": record(payload[spec["intake"]]),
        "accepted_input_fingerprints": intake["installed_dependency_fingerprints"],
        "protected_checkout_files": intake["protected_checkout_files"],
        "protected_absent_agents_files": intake["protected_absent_agents_files"],
        **compilation,
    }
    for receipt, mode, status in (
            (prepare, "prepare", "EXACT_ORIGINAL_CENTRAL_ONE_FOUR_PREPARED"),
            (admit, "admit", "EXACT_ORIGINAL_CENTRAL_ONE_FOUR_AND_PARTIAL_LEDGER_ADMITTED")):
        require(receipt["schema"] == "serotine90-original-central-one-resume-v1"
                and receipt["mode"] == mode and receipt["status"] == status
                and receipt["complete_original_acceptance"] is False
                and receipt["source_writes"] == receipt["compiler_invocations"]
                    == receipt["kernel_replay_invocations"]
                    == receipt["new_acceptance_keys_synthesized"] == 0
                and receipt["ledger_writes"] == (0 if mode == "prepare" else 1)
                and receipt["pending_product_writes"] == (0 if mode == "prepare" else 28),
                "Original central-one prepare/admit result differs")
        for name, expected in context.items():
            require(receipt[name] == expected, "Original resume authentication differs: " + name)
        require(receipt["destinations_absent_before_copy"]
                    == sorted(compilation["original_product_records"])
                and isinstance(receipt["original_donor_directory"], str)
                and Path(receipt["original_donor_directory"]).name
                    == spec["runtime"] + "-resume-original",
                "Original resume input/destination scope differs")
    require(prepare["original_donor_directory"] == admit["original_donor_directory"]
            and prepare["installed_pending_fingerprints"] == {}
            and admit["prepare_receipt"] == record(payload[spec["prepare"]])
            and admit["installed_partial_ledger"] == compilation["original_partial_ledger"]
            and set(admit["installed_pending_fingerprints"])
                == set(compilation["original_product_records"]),
            "Original28 installed identity coverage differs")
    for name, fingerprint in admit["installed_pending_fingerprints"].items():
        check_record(payload[name], fingerprint, "Original28 fingerprint byte identity: " + name)
        require(fingerprint["size"] == len(payload[name])
                and all(type(fingerprint[k]) is int
                        for k in ("inode", "device", "size", "mtime_ns", "ctime_ns")),
                "Original28 filesystem identity schema differs: " + name)
    return prepare, admit


def validate_centralone_original(bundle, authorities, parser):
    spec, metadata = CENTRALONE_PRODUCER, producer_metadata("centralone")
    payload, nested = bundle["payload"], bundle["nested"]
    old_bundles, old_results = nested["originals"], nested["results"]
    require(set(old_bundles) == set(old_results) == {"uniform", "history"},
            "Complete old30 validation must precede current4 admission")
    manifest = validate_centralone_manifest(payload, metadata["base_commit"])
    intake = parse_json(payload[spec["intake"]], "Accepted central-one original intake")
    info = validate_centralone_intake(
        payload, intake, metadata["source_commit"], metadata["base_commit"], old_bundles, old_results)
    compilation = validate_centralone_compilation(bundle, intake, parser)
    prepare, admit = validate_centralone_resume_receipts(payload, intake, compilation)
    report = parse_json(payload[spec["report"]], "Accepted central-one full canonical report")
    validate_report(report, metadata["source_commit"])
    require(report["mode"] == "changed" and report["base"] == metadata["base_commit"]
            and report["requested_build_modules"] == sorted(spec["modules"])
            and report["requested_audit_projects"] == [spec["project"]]
            and report["phases"]["build"]["selected_module_count"] == 4
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 4,
            "Accepted central-one complete4-module/full4-audit scope differs")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == 4 and replay["requested_replay_count"] == 2
            and replay["accepted_unchanged_count"] == 2 and replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == spec["keys"],
            "Original current report must retain prior2 plus new2 SAME-object keys")
    audit = report["endpoint_audits"][spec["project"]]
    require(audit["requested"] == spec["audits"]
            and set(audit["observed_axioms"]) == set(spec["audits"]),
            "Accepted central-one full ordered endpoint audit differs")
    for axioms in audit["observed_axioms"].values():
        require(isinstance(axioms, list) and set(axioms) == AXIOMS,
                "Accepted central-one endpoint lacks the exact standard-three audit")
    ledger = parse_json(payload[LEDGER], "Genuine original6535 completed ledger")
    baseline = old_results["uniform"]["ledger"]
    partial = parse_json(nested["resume"][LEDGER], "Genuine original6231 partial ledger")
    require(ledger == {**baseline, **spec["keys"]}
            and ledger == {**partial, **spec["new_keys"]}
            and FOUNDATION not in ledger
            and record(payload[LEDGER]) == metadata["ledger_pin"],
            "Original completed6535 ledger is not the exact genuine two-step extension")
    identities = {}
    for module in spec["old_modules"]:
        source = payload[source_path(module)]
        key = replay_key(payload[object_stem(module) + ".olean"],
                         payload[object_stem(module) + ".trace"])
        require(git_blob(source) == APPLICATION_ACCEPTED_SOURCE_BLOBS[module]
                and parser.imports(source.decode()) == APPLICATION_ACCEPTED_IMPORTS[module]
                and key == APPLICATION_ACCEPTED_KEYS[module]
                and (module not in ledger or ledger[module] == key),
                "Accepted central-one retained source/object/import differs: " + module)
        if module in spec["old_imported_modules"]:
            require(report["source_modules_sha256"][module] == sha(source),
                    "Accepted central-one actual imported source report differs: " + module)
        identities[module] = {
            "source_sha256": sha(source), "accepted_key": key, "unchanged_file_count": 8,
            "donor": APPLICATION_MODULE_DONORS[module]}
    for module in spec["modules"]:
        require(report["source_modules_sha256"][module] == sha(payload[source_path(module)])
                and replay_key(payload[object_stem(module) + ".olean"],
                               payload[object_stem(module) + ".trace"])
                    == spec["keys"][module] == ledger[module],
                "Accepted central-one source/object/trace receipt differs: " + module)
    acceptance = parse_json(payload[spec["acceptance"]], "Accepted central-one raw full acceptance")
    require(acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
            and acceptance["source_commit"] == metadata["source_commit"]
            and acceptance["fresh_modules"] == spec["modules"]
            and acceptance["fresh_replay_keys"] == spec["keys"]
            and acceptance["prior_first_replayed_module_keys"] == spec["prior_keys"]
            and acceptance["new_first_replayed_module_keys"] == spec["new_keys"]
            and acceptance["original_compiled_module_count"] == 4
            and acceptance["modules_recompiled_in_current_run"] == 0
            and acceptance["original_dependency_product_count"] == 210
            and acceptance["original_dependency_products_and_stat_fingerprints_unchanged"] is True
            and acceptance["all28_original_pending_product_fingerprints_unchanged"] is True
            and acceptance["fresh_build_products"] == compilation["original_product_records"]
            and acceptance["dependency_identities_unchanged"] == identities
            and acceptance["unexpected_dependency_build_log_lines"] == []
            and acceptance["audited_endpoints"] == spec["audits"]
            and acceptance["observed_axioms"] == audit["observed_axioms"]
            and acceptance["explicit_endpoint_argument_counts"] == spec["argument_counts"]
            and acceptance["complete_source_public_types"] == spec["public_types"]
            and acceptance["public_result_types"] == spec["result_types"],
            "Original full23/17/26/13 acceptance or238-product preservation differs")
    expected_acceptance = {
        "imported_module_keys": info["imported_module_keys"],
        "retained_not_imported_modules": info["retained_not_imported_modules"],
        "observed_ledger_membership": info["observed_ledger_membership"],
        "absent_accepted_ledger_keys": info["absent_accepted_ledger_keys"],
        "separately_accepted_keys_absent_from_live_ledger":
            info["separately_accepted_keys_absent_from_live_ledger"],
        "known_absent_accepted_ledger_keys": info["known_absent_accepted_ledger_keys"],
        "foundation_entry_present_in_original_ledger": False,
        "original_authority_helpers": info["authority_helpers"],
        "original_bindings": info["original_bindings"],
        "original_producers": info["producers"],
        "original_raw_receipts": info["original_raw_receipts"],
        "original_producer_histories": info["original_producer_histories"],
        "shared_original_source_product_sets": info["shared_original_source_product_sets"],
        "preserved_original_ledgers": info["preserved_original_ledgers"],
        "original_live_ledger": info["live_ledger"],
        "original_compilation_and_partial_replay_producer": compilation["original_producer"],
        "original_compilation_and_partial_replay_receipt_pins": compilation["original_receipt_pins"],
        "resume_admission": record(payload[spec["admit"]]),
        "provenance_only_modules": spec["old_provenance"],
    }
    for name, expected in expected_acceptance.items():
        require(acceptance[name] == expected, "Original complete central-one history differs: " + name)
    log = payload[spec["log"]].decode("utf-8")
    require(log, "Original current canonical log is absent")
    for module in [*spec["old_modules"], *spec["modules"]]:
        for verb in ("Built", "Building", "Rebuilt", "Compiling"):
            require(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(verb)
                              + r"\s+" + re.escape(module) + r"(?![A-Za-z0-9_.])", log) is None,
                    "An original accepted or compiled module was rebuilt: " + module)
    current_authorities = {
        module: {"donor": "centralone", "path": spec["report"]} for module in spec["modules"]}
    require(all(APPLICATION_ACCEPTANCE_AUTHORITIES[m] == current_authorities[m]
                for m in spec["modules"]),
            "New four accepted authority paths must point to the complete current report")
    history = producer_history("centralone", intake, acceptance, payload)
    return {"report": report, "acceptance": acceptance, "intake": intake, "ledger": ledger,
            "authorities": current_authorities, "history": history}


def centralone_producer_history(intake, acceptance, payload):
    spec = CENTRALONE_PRODUCER
    return {
        "accepted_producer": producer_receipt("centralone"),
        "original_producers": intake["producers"],
        "original_producer_histories": intake["original_producer_histories"],
        "original_bindings": intake["original_bindings"],
        "original_raw_receipts": intake["original_raw_receipts"],
        "preserved_original_ledgers": intake["preserved_original_ledgers"],
        "shared_original_source_product_sets": intake["shared_original_source_product_sets"],
        "original_live_ledger": intake["live_ledger"],
        "completed_live_ledger": {"path": LEDGER, **record(payload[LEDGER]),
                                 "entries_synthesized": 0},
        "original_compilation_and_partial_replay_producer":
            acceptance["original_compilation_and_partial_replay_producer"],
        "original_compilation_and_partial_replay_receipt_pins":
            acceptance["original_compilation_and_partial_replay_receipt_pins"],
        "original_resume_preparation": parse_json(payload[spec["prepare"]],
                                                 "Retained original preparation"),
        "original_resume_admission": parse_json(payload[spec["admit"]],
                                               "Retained original admission"),
        "all_original_module_keys": acceptance["fresh_replay_keys"],
        "prior_first_replayed_module_keys": acceptance["prior_first_replayed_module_keys"],
        "new_first_replayed_module_keys": acceptance["new_first_replayed_module_keys"],
        "full_audit_argument_counts": acceptance["explicit_endpoint_argument_counts"],
        "complete_source_public_types": acceptance["complete_source_public_types"],
    }


def expected_manifest(restorer_blob, base_commit):
    return {
        "base_commit": base_commit,
        "targets": [{
            "module": m, "source_path": source_path(m), "source_git_blob": APPLICATION_BLOBS[m],
            "source_checkpoint_path": APPLICATION_PACKET + "/" + m.rsplit(".", 1)[1] + ".lean.txt",
            "imports": APPLICATION_IMPORTS[m], "endpoints": APPLICATION_ENDPOINTS[m],
        } for m in APPLICATION_MODULES],
        "registry_path": "lean/registry.d/" + APPLICATION_PROJECT + ".json",
        "registry_key": APPLICATION_PROJECT, "workflow_path": APPLICATION_WORKFLOW,
        "endpoints": list(APPLICATION_AUDITS),
        "imported_audit_inputs": list(APPLICATION_IMPORTED_AUDIT_INPUTS),
        "audit_explicit_argument_counts": dict(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "audit_public_types": dict(APPLICATION_PUBLIC_TYPES),
        "audit_result_types": dict(APPLICATION_RESULT_TYPES),
        "source_audit_declarations": dict(APPLICATION_SOURCE_AUDITS),
        "allowed_standard_imports": list(APPLICATION_STANDARD_IMPORTS),
        "fresh_module_dependencies": dict(APPLICATION_FRESH_DEPENDENCIES),
        "expected_fresh_modules": 7, "expected_fresh_replays": 7,
        "expected_audited_endpoints": 9, "expected_imported_project_modules": 26,
        "expected_restored_project_modules": 34,
        "expected_original_product_count": 238, "expected_installed_file_count": 239,
        "accepted_dependencies": dict(APPLICATION_ACCEPTED_KEYS),
        "imported_dependencies": dict(APPLICATION_IMPORTED_KEYS),
        "dependency_donors": dict(APPLICATION_MODULE_DONORS),
        "retained_not_imported_modules": list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
        "acceptance_authorities": dict(APPLICATION_ACCEPTANCE_AUTHORITIES),
        "ownership_files": list(APPLICATION_OWNER_PINS),
        "ownership_file_blobs": dict(APPLICATION_OWNER_PINS),
        "ownership_file_donors": dict(APPLICATION_OWNER_DONORS),
        "support_file_blobs": dict(APPLICATION_SUPPORT_FILES),
        "authority_helper_blobs": {
            row["path"]: row["git_blob"] for row in APPLICATION_AUTHORITY_HELPERS.values()},
        "donors": [producer_metadata(tag) for tag in PRODUCER_TAGS],
        "live_ledger_donor": "centralone",
        "known_absent_accepted_ledger_keys": dict(APPLICATION_KNOWN_ABSENT_KEYS),
        "additional_ledger_membership": "OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
        "provenance_only_modules": list(APPLICATION_PROVENANCE_ONLY_MODULES),
        "resource_limits": {"restore_wall_seconds": 300, "native_wall_seconds": 1800,
                            "native_cpu_seconds": 1800, "virtual_memory_kib": 8388608,
                            "imported_audit_wall_seconds": 480, "audit_file_wall_seconds": 60,
                            "lean_num_threads": 1},
        "restorer_source_git_blob": restorer_blob,
    }


def main():
    require(len(sys.argv) == 5, "Usage: restore_inputs.py UNIFORM_DONOR HISTORY_DONOR CENTRALONE_DONOR RECEIPT")
    root = Path.cwd().resolve(strict=True)
    packet = Path(__file__).resolve(strict=True).parent
    require(packet.relative_to(root).as_posix() == APPLICATION_PACKET, "Wrong fixed application packet")
    directories = {}
    for tag, argument in zip(PRODUCER_TAGS, sys.argv[1:4]):
        original = Path(argument)
        require(not original.is_symlink(), "Original donor directory is a symlink: " + tag)
        directory = original.resolve(strict=True)
        require(directory.is_dir(), "Extracted original donor required: " + tag)
        directories[tag] = directory
    require(len(set(directories.values())) == 3, "Original donor views coincide")
    require(directories["uniform"] == directories["centralone"] / "original" / "uniform"
            and directories["history"] == directories["centralone"] / "original" / "history",
            "Old donor views must be the exact nested current original archive")
    receipt = Path(sys.argv[4]).absolute()
    require(not receipt.exists() and not receipt.is_symlink(), "Receipt already exists")
    state = {
        "schema": "serotine90-nine-fifteen-central-zero-residual-controls-intake-v1",
        "status": "VALIDATING_ORIGINAL_INPUTS", "carrier_commit": os.environ.get("GITHUB_SHA"),
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "new_mathematical_results": 0,
        "used_original_files": {tag: {} for tag in PRODUCER_TAGS},
    }
    write_receipt(receipt, state)
    try:
        require_application_target_pins()
        require(isinstance(state["carrier_commit"], str)
                and re.fullmatch(r"[0-9a-f]{40}", state["carrier_commit"]),
                "Actual candidate identity is unavailable")
        manifest_raw = regular_bytes(packet, "candidate-inputs.json")
        manifest = parse_json(manifest_raw, "application candidate manifest")
        base = manifest["base_commit"]
        require(isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base),
                "Fresh application base remains unresolved")
        runner_raw = regular_bytes(packet, "restore_inputs.py")
        require(manifest == expected_manifest(git_blob(runner_raw), base),
                "Fixed application manifest/source/authority/scope differs")
        state["candidate_manifest"] = record(manifest_raw)
        state["candidate_base_commit"] = base
        state["target_modules"] = list(APPLICATION_MODULES)
        state["requested_new_audits"] = list(APPLICATION_AUDITS)
        state["explicit_endpoint_argument_counts"] = dict(APPLICATION_EXPLICIT_ARGUMENT_COUNTS)
        state["complete_source_public_types"] = dict(APPLICATION_PUBLIC_TYPES)
        state["public_result_types"] = dict(APPLICATION_RESULT_TYPES)
        authorities = load_authorities(root)
        parser = load_pinned_parser(root)
        bundles, results = {}, {}
        for tag in PRODUCER_TAGS:
            bundles[tag] = read_original_producer(
                tag, directories[tag], root, authorities, parser, state)
            results[tag] = validate_original_producer(tag, bundles[tag], authorities, parser)
        selected = validate_selected_inputs(bundles, results, parser)
        original_ledger_raw = bundles["centralone"]["payload"][LEDGER]
        original_ledger = results["centralone"]["ledger"]
        membership = observed_ledger_membership(original_ledger)
        absent = [m for m in APPLICATION_ACCEPTED_MODULES if not membership[m]["present"]]
        require(all(m not in original_ledger for m in APPLICATION_MODULES),
                "A fresh application replay key already exists in the genuine original ledger")
        protected = {name: regular_bytes(root, name) for name in CONTROLS}
        for tag in PRODUCER_TAGS:
            for name in CONTROLS:
                require(protected[name] == bundles[tag]["payload"][name],
                        "Original/current canonical controls differ: " + tag + "/" + name)
        for path in packet.rglob("*"):
            if path.is_file():
                name = path.relative_to(root).as_posix()
                protected[name] = regular_bytes(root, name)
        for module in APPLICATION_ACCEPTED_MODULES:
            name = source_path(module)
            data = selected[module][name]
            require(regular_bytes(root, name) == data,
                    "Checkout does not contain the exact accepted source: " + module)
            protected[name] = data
        for name, pin in APPLICATION_OWNER_PINS.items():
            data = bundles[APPLICATION_OWNER_DONORS[name]]["payload"][name]
            require(git_blob(data) == pin and regular_bytes(root, name) == data,
                    "Original ownership/custody source differs: " + name)
            protected[name] = data
        for name, pin in APPLICATION_SUPPORT_FILES.items():
            data = bundles["uniform"]["payload"][name]
            require(git_blob(data) == pin and regular_bytes(root, name) == data,
                    "Unchanged original growth authority helper differs: " + name)
            protected[name] = data
        for row in APPLICATION_AUTHORITY_HELPERS.values():
            data = regular_bytes(root, row["path"])
            require(git_blob(data) == row["git_blob"], "Original authority helper changed")
            protected[row["path"]] = data
        for target in manifest["targets"]:
            module = target["module"]
            data = regular_bytes(root, target["source_path"])
            require(git_blob(data) == APPLICATION_BLOBS[module]
                    and regular_bytes(root, target["source_checkpoint_path"]) == data
                    and parser.imports(data.decode()) == APPLICATION_IMPORTS[module]
                    and declared_audits(module, data) == APPLICATION_SOURCE_AUDITS[module],
                    "Fresh application source/import/full-endpoint binding differs")
            require_application_audit_contract(manifest, module, data)
            protected[target["source_path"]] = data
            protected[target["source_checkpoint_path"]] = data
        registry_name = manifest["registry_path"]
        registry_raw = regular_bytes(root, registry_name)
        registry = parse_json(registry_raw, "Fresh application registry")
        require(list(registry) == [APPLICATION_PROJECT], "Unexpected fresh registry owner")
        entry = registry[APPLICATION_PROJECT]
        require(entry["roots"] == entry["modules"] == APPLICATION_MODULES
                and entry["endpoints"] == APPLICATION_AUDITS
                and entry["endpoint_modules"] == {
                    e: m for m in APPLICATION_MODULES for e in APPLICATION_ENDPOINTS[m]},
                "Fresh registry source/endpoint ownership differs")
        protected[registry_name] = registry_raw
        protected[APPLICATION_WORKFLOW] = regular_bytes(root, APPLICATION_WORKFLOW)
        present_agents, absent_agents = authorities["uniform"].agent_snapshots(
            root, list(protected))
        protected.update(present_agents)
        target_products = [name for m in APPLICATION_MODULES for name in build_paths(m)]
        for name in target_products:
            require(not safe_path(root, name).exists(), "Fresh target product already exists: " + name)
        install = {name: selected[m][name] for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)}
        require(len(install) == 238, "Wrong original238-product scope")
        install[LEDGER] = original_ledger_raw
        require(len(install) == 239, "Wrong original239-file plan")
        for name, data in install.items():
            destination = safe_path(root, name)
            if destination.exists():
                require(destination.is_file() and regular_bytes(root, name) == data,
                        "Different preexisting original destination: " + name)
        state["accepted_module_keys"] = dict(APPLICATION_ACCEPTED_KEYS)
        state["imported_module_keys"] = dict(APPLICATION_IMPORTED_KEYS)
        state["retained_not_imported_modules"] = list(APPLICATION_RETAINED_NOT_IMPORTED_MODULES)
        state["dependency_donors"] = dict(APPLICATION_MODULE_DONORS)
        state["acceptance_authorities"] = dict(APPLICATION_ACCEPTANCE_AUTHORITIES)
        state["producers"] = {tag: producer_receipt(tag) for tag in PRODUCER_TAGS}
        state["original_producer_histories"] = {
            tag: results[tag]["history"] for tag in PRODUCER_TAGS}
        state["original_bindings"] = {
            tag: record(bundles[tag]["payload"]["artifact-bindings.json"]) for tag in PRODUCER_TAGS}
        state["original_raw_receipts"] = {
            tag: {name: record(bundles[tag]["payload"][name])
                  for name in PRODUCERS[tag]["raw_receipt_pins"]} for tag in PRODUCER_TAGS}
        state["authority_helpers"] = {
            tag: {"path": row["path"], "git_blob": row["git_blob"],
                  **record(regular_bytes(root, row["path"]))}
            for tag, row in APPLICATION_AUTHORITY_HELPERS.items()}
        state["dependency_original_files"] = {
            m: {name: application_input_path(m, name) for name in [source_path(m), *build_paths(m)]}
            for m in APPLICATION_ACCEPTED_MODULES}
        state["protected_checkout_files"] = {name: record(data) for name, data in protected.items()}
        state["protected_absent_agents_files"] = absent_agents
        state["validated_install_plan"] = {name: record(data) for name, data in install.items()}
        state["live_ledger"] = {
            "donor": "centralone", "path": LEDGER, **record(original_ledger_raw), "entries_synthesized": 0}
        state["known_absent_accepted_ledger_keys"] = dict(APPLICATION_KNOWN_ABSENT_KEYS)
        state["observed_ledger_membership"] = membership
        state["absent_accepted_ledger_keys"] = absent
        state["separately_accepted_keys_absent_from_live_ledger"] = {
            m: APPLICATION_ACCEPTED_KEYS[m] for m in absent}
        state["shared_original_source_product_sets"] = {
            m: {"donors": list(PRODUCER_TAGS), "files": {
                name: record(bundles["uniform"]["payload"][name])
                for name in [source_path(m), *build_paths(m)]}}
            for m in APPLICATION_SHARED_MODULES}
        state["preserved_original_ledgers"] = {
            tag: {"path": LEDGER, **record(bundles[tag]["payload"][LEDGER]),
                  "installed_live": tag == "centralone"}
            for tag in PRODUCER_TAGS}
        state["foundation_entry_present_in_original_ledger"] = FOUNDATION in original_ledger
        state["target_products_absent"] = target_products
        state["target_ledger_entry_absent"] = True
        state["provenance_only_modules"] = list(APPLICATION_PROVENANCE_ONLY_MODULES)
        state["download_integrity_scope"] = (
            "One exact accepted central-one archive retains the complete uniform and history originals. "
            "All three raw bindings and every bound member are authenticated, including the exact "
            "original518620 compiled objects and prior2 replay ledger, original518675 remaining2 first "
            "replays and all4 full23/17/26/13 audits. Only the genuine6535-byte current ledger is installed. "
            "Original5937/3888-byte historical ledgers remain separate; no entries are synthesized. "
            "This extracted-directory reader does not claim to rehash unavailable ZIP bytes.")
        state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"
        write_receipt(receipt, state)
        for name, data in install.items():
            install_exact(root, name, data)
        for name, data in install.items():
            require(regular_bytes(root, name) == data, "Original installed bytes changed: " + name)
        for name, data in protected.items():
            require(regular_bytes(root, name) == data, "Protected checkout bytes changed: " + name)
        for name in absent_agents:
            require(not safe_path(root, name).exists(), "Intake created an instruction file: " + name)
        require(regular_bytes(root, LEDGER) == original_ledger_raw
                and parse_json(regular_bytes(root, LEDGER), "Installed genuine ledger") == original_ledger,
                "Original live ledger bytes changed or were supplemented")
        for name in target_products:
            require(not safe_path(root, name).exists(), "Intake created a fresh target product: " + name)
        state["installed_original_files"] = dict(state["validated_install_plan"])
        state["installed_dependency_fingerprints"] = {
            name: installed_file_fingerprint(root, name)
            for m in APPLICATION_ACCEPTED_MODULES for name in build_paths(m)}
        require(len(state["installed_dependency_fingerprints"]) == 238,
                "Wrong original238-product fingerprint coverage")
        state["status"] = APPLICATION_SUCCESS
        write_receipt(receipt, state)
        print(json.dumps({
            "status": APPLICATION_SUCCESS, "receipt": str(receipt), "target_modules": APPLICATION_MODULES,
            "accepted_dependency_modules": 34, "imported_dependency_modules": 26,
            "installed_build_products": 238, "installed_original_files": 239,
            "ownership_files": 21, "registry_files": 21,
            "original_producer_modules": {"uniform": 2, "history": 2, "centralone": 4},
            "original_producer_audits": {"uniform": 2, "history": 2, "centralone": 4},
            "known_absent_keys": len(APPLICATION_KNOWN_ABSENT_KEYS),
            "observed_absent_selected_keys": len(absent),
            "live_ledger_donor": "centralone",
            "fresh_modules_pending": 7, "fresh_first_replays_pending": 7, "fresh_audits_pending": 9,
            "compiler_invocations": 0, "lake_build_invocations": 0, "kernel_replay_invocations": 0,
        }, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        try:
            write_receipt(receipt, state)
        except BaseException as receipt_error:
            print("Could not update failure receipt: " + str(receipt_error), file=sys.stderr)
        raise


def producer_history(tag, intake, acceptance, payload):
    if tag == "centralone":
        return centralone_producer_history(intake, acceptance, payload)
    if tag == "uniform":
        names = (
            "producer", "original_nine15_control_producer", "original_zero_control_producer",
            "original_exit_producer", "original_sixth_producer", "original_continuation_producer",
            "original_profiles_producer", "original_ng_history_producer", "original_control_producer",
            "original_growth_producer", "original_neighbour_producer",
            "original_early_acceptance_authorities", "original_foundation_authority")
        runtime = PRODUCERS[tag]["runtime"]
        prepare = parse_json(payload[runtime + "-pending-core-prepare.json"], "Original preparation history")
        admit = parse_json(payload[runtime + "-pending-core-admit.json"], "Original admission history")
        return {
            "accepted_producer": producer_receipt(tag),
            "intake_history": {name: intake[name] for name in names},
            "acceptance_history": {name: value for name, value in acceptance.items()
                                   if name.startswith("original_") or name.startswith("pending_core_")},
            "original_binding_history": intake["original_bindings"],
            "original_live_ledger": intake["live_ledger"],
            "compiled_core_preparation": prepare, "compiled_core_admission": admit,
            "complete_failed_original_binding": prepare["original_binding"],
        }
    require(tag == "history", "Unknown original history")
    return {
        "accepted_producer": producer_receipt(tag),
        "original_producers": intake["producers"],
        "producer_authority_histories": intake["producer_authority_histories"],
        "original_bindings": intake["original_bindings"],
        "preserved_original_ledgers": intake["preserved_original_ledgers"],
        "shared_original_source_product_sets": intake["shared_original_source_product_sets"],
        "original_live_ledger": intake["live_ledger"],
        "original_dependency_donors": intake["dependency_donors"],
        "original_absent_accepted_ledger_keys": intake["absent_accepted_ledger_keys"],
    }


if __name__ == "__main__":
    main()
