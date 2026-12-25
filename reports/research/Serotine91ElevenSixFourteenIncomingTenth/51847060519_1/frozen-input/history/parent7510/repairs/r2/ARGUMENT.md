# IncomingSeventh R2: exact observed-failure repair

## Recorded outcome

The original R1 candidate 40506190506ce2dad022d6244c3748e17456c59a produced carrier fb36db34c684a7729256601ebe084eed5a2489a4, run 51819599834, job 160203215761. The only native process was compilation, which exited 1 after 12.999832311999995 seconds. The target remains unaccepted. The unchanged source was 14002 bytes with SHA-256 b590a7edbd7b26d1b34a4d85a7cd9be12bf1bf4feeb931782e5e8fb312dab676.

The exact original log contains eight error blocks: one parser error at 181:8; four omega failures at 157:41; and three enclosing residual goals at 180:38, 180:6, and 70:61. The final three follow the malformed local proof block. No unreported source location or successful elaboration is inferred.

## Fixed-head normalization at the observed scalar site

Write x = f 5, c = carry f 6, b = carry f (F-5), and z = carry f (F-6). Existing admissibility already gives c,b,z <= 1, x <= 18, and b = (x+z)/10. These are the original actual carries; no independent bit variables are substituted.

The existing head alternatives are f 4 = 8 or f 4 = 17. In the first branch, rewriting that exact head into fLow5, fBack4 and fToA5 gives carry f 5 = carry f (F-4) = 0. In the second branch, both carries equal 1. These conclusions use only the existing bit bounds.

Combining either normalized growth equation with a 5 = 14 and the original column equation gives the same linear equality:

    x + b = 6 + 10*c.

If c = 0, then x <= 6. Since z <= 1, the actual back equation gives b = 0, hence x = 6.

If c != 0, then the existing bound forces c = 1. Since b <= 1, the linear equality gives x >= 15. Together with x <= 18 and z <= 1, the actual back equation gives b = 1, hence x = 15.

This replaces exactly the original three-line f5Cases proof. It retains the same two supplied head alternatives and the same binary carry split. It adds no enumeration, new rank fact, public assumption, row replacement, theorem declaration, or dependency.

## Parser repair

The original nested proof of output a 6 <= 7 had its by_cases tactic aligned with the enclosing have. R2 adds exactly two leading spaces to that one existing tactic line. The following omega remains at the outer branch indentation. Its arithmetic and the existing low-carry case split are unchanged.

## Preservation and validation

All three public signatures, all private helper declarations, both actual wrapper proof bodies, all options/imports, and the final fifteen-clause physical tuple are byte-identical. The full 3142-byte imported audit is unchanged and regenerates exactly from the retained full3 metadata.

The two recorded replacements reverse exactly to the actual failed source. All eleven original custody files and the complete original raw wrapper rehash to the verifier's immutable pins. The previous 074/2b24 failure and the R1 source/review ancestry remain part of the retained history.

Only in-memory JavaScript string transformations, SHA-256 checks and audit regeneration were executed. No Lean/compiler/checker/native process or ref mutation was performed. Native correctness and acceptance remain pending independent source review, controller review and a root-authorized original run.
