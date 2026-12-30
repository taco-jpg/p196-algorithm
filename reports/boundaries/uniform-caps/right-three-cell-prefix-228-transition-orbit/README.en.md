> **English reading copy.** This copy uses the [incoming English text](https://github.com/taco-jpg/p196-algorithm/blob/ba02828ee963ea1b3c20beab4d38ecb456b876a6/reports/research/AAECRightPrefixThreeOrbit/README.md). The [preserved original](README.md) retains its exact source bytes and verification bindings. Status statements, commands, and code paths below describe that historical checkpoint; this reading copy does not assert acceptance of the current migrated tree.

# Original 228-transition three-cell prefix orbit

Status: accepted strict Lean theorem; P196 remains unresolved.

`N76RightPrefixThree.right228_prefix3_orbit` consumes the previously accepted physical three-cell theorem on every transition of an actual `Right228 R rotation` orbit. Every row may have its own width, with all widths at least four. The theorem retains arbitrary scalar rotation, the actual modulo-228 successor, and the closing transition 227 to 0. It neither identifies rows 114 phases apart nor establishes that a prefix orbit extends to a complete cap.

The exact source SHA-256 is `ca5b69eb5f80bc58216bb614296d01d0942d4884d349c0b8882ade04632ba8a7`; Git blob `975135e7c53646c16b2b03714100dace84667eb1`. The source module is `P196.UniformCapGluing.RightPrefixThreeApplication`.

## Actual verification

Attempt03 compiled successfully in 1.7270502299999748 seconds and passed official same-object `lean4checker` replay in 1.2280319220000138 seconds. All 108 imported source/object pairs were unchanged; no dependencies were rebuilt. The accepted object SHA-256 is `ae3994db5c5d255e73ed1d5ab2d5d3d91fa6e30b4f10d9c7674ba3946421abf4`. The endpoint uses only `propext` and `Quot.sound`; no placeholders, custom axioms, or native decision proofs are used.

The actual gate report is `6ebfb05a35845e62bc62c8e6e531aa98590758962ec2ea71dad4ffedeb741f74`; the manifest is `ca089cb49396dbc29763d99106c86fb6c26e020a15b230755ca337421f0456e9`. Independent actual review is `d5f2deecb613341f3086da31dde8e378a338e1564d566e221f47d54df294661f`, Git blob `217738adb5dcf38604633f90a55287b0aa040a55`.

Attempt01 lost its executor before a native exit was observed. Attempt02 exited 1 after an ENOSPC error while writing a receipt; compiler and replay exits were not captured. These attempts are retained as interruptions, not accepted proofs. Attempt03 is the sole successful actual acceptance recorded here.

## Retained evidence

Full recovery artifact: `P196_RightPrefixThree_Orbit_Verified_000001.tar.gz`, Library `libfile_6dd3c1417a60819180af8bfbbede0c24`, version 0, 15,266,577 bytes, SHA-256 `1c85a49b0b1d4aefa2d0bd2f209e13babae0b022492410e4d5aae3a90db0d052`. It includes the accepted 108-import carrier and the target object.

The text evidence ZIP has 35 members, 152,334 bytes, SHA-256 `20524afdc9bbef4001f24298526dcf6b17913b380eb76486d207fddf39e766fd`, Git blob `bd0200b42f94e9edb25890d1dc9b08b82b673202`. Its target object is losslessly represented by gzip/base64 and bound to the accepted object hash. This report intake does not claim a new repository-wide Lean replay.

This theorem supplies necessary local constraints for continued cap construction and finite obstruction searches. No cap witness, global obstruction, or decision of P196 is asserted.
