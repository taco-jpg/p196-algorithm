# Reproduce the independent H14/P9 source review

Status: SOURCE_API_SCOPE_ONLY_UNCOMPILED.

1. Whole-read author complete 6a27e1dad240b98c4b8989cd751368bf496f0c5e and receipt 5055208ecb46f8687608ccbce31136c75278109d. Authenticate all 16 embedded members.
2. Recover the 27 frozen author inputs from INPUTS.json. The exact held bodies from the closed P1/0 review may be reused after checking their complete identities. Obtain the four additional independent inputs: the original observer checker/report and the later parent peer decision/receipt.
3. Reproduce the author's saved checker using its complete CHECK_HELPERS, INPUT_MAP and REPRODUCE.md. Compare JSON.stringify(report,null,2)+"\n" byte-exactly to the selected 1,625/1,625 report.
4. Whole-read the three H/S/P helper blobs pinned by INPUTS.json. Construct each with Function(body)(). These implement byte identities and source-text extraction, not Lean elaboration.
5. Whole-read checks/REVIEW_CHECKER.js and construct:
   const check = Function("return (" + checker + ")")();
   const result = check(H,S,P,inputs,authorCompleteBody,authorReceiptBody,extraInputs,authorObservedReportBody);
   const exact = JSON.stringify(result,null,2) + "\n";
   Compare the exact body with the standalone checks/REVIEW_REPORT_FULL.json. The final result is 2,579/2,579.
6. The compact REVIEW_REPORT.json contains every final check name and outcome. CONTRACTS.json retains complete selected public contracts and used owner bodies. MATHEMATICAL_REVIEW.json records the 32 independent source/mathematical topics.
7. Keep the original 1,624/1,625 author observer record and pending-at-construction parent label unchanged. PARENT_PEER_ADDENDUM.json supplies the later closed parent provenance separately.

This procedure performs SOURCE/DATA comparisons only. It does not invoke Lean, a host process, kernel or provider verification, scalar enumeration, or any branch/ref action.
