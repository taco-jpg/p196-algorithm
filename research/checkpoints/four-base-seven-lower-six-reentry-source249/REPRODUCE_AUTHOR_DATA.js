function reproduceSource249AuthorData(files) {
  const paths=["tools/FINGERPRINT.js","tools/TYPE_PARSER.js","tools/DECLARATION_EXTRACTOR.js","AUTHOR_DATA_CHECK.js",
    "source/OneEightLow111FourBaseSevenLowerSixReentry.lean","source/OneEightLow111FourBaseSevenLowerSixReentryLiteralAudit.lean",
    "dependencies/SmallSurvivorSuccessor.lean.txt","dependencies/FourLowerFiniteExit_CURRENT_REPAIR.lean.txt",
    "dependencies/FourLowerFiniteExit_ORIGINAL_FAILED.lean.txt","dependencies/FourLowerFiniteExitLiteralAudit.lean.txt",
    "dependencies/FourBaseTwoLowerOne.lean.txt","dependencies/FourBaseTwoEighteenReturn.lean.txt","dependencies/FourBaseTwoMiddleReturn.lean.txt",
    "dependencies/FourBaseTwoExhaustiveReturn.lean.txt","dependencies/FourBaseTwoExhaustiveReturn_GENUINE_REVIEW.json",
    "dependencies/HeadTenTransientReflectedCarries.lean.txt","dependencies/HeadTenTransientReflectedCarries_ACTUAL_ADMISSION.json","REUSE_AND_EXACT_INVERSE.json"];
  for(const path of paths)if(typeof files[path]!=="string")throw Error("Missing whole body: "+path);
  const reuse=JSON.parse(files["REUSE_AND_EXACT_INVERSE.json"]);
  const verify=(0,eval)(files["tools/FINGERPRINT.js"]+"\n"+files["tools/TYPE_PARSER.js"]+"\n"+
    files["tools/DECLARATION_EXTRACTOR.js"]+"\n"+files["AUTHOR_DATA_CHECK.js"]+"\nverifySource249;");
  return verify({
    source:files["source/OneEightLow111FourBaseSevenLowerSixReentry.lean"],
    audit:files["source/OneEightLow111FourBaseSevenLowerSixReentryLiteralAudit.lean"],
    source228:files["dependencies/SmallSurvivorSuccessor.lean.txt"],
    source242:files["dependencies/FourLowerFiniteExit_CURRENT_REPAIR.lean.txt"],
    source242Failed:files["dependencies/FourLowerFiniteExit_ORIGINAL_FAILED.lean.txt"],
    audit242:files["dependencies/FourLowerFiniteExitLiteralAudit.lean.txt"],
    source244:files["dependencies/FourBaseTwoLowerOne.lean.txt"],
    source246:files["dependencies/FourBaseTwoEighteenReturn.lean.txt"],
    source247:files["dependencies/FourBaseTwoMiddleReturn.lean.txt"],
    source248:files["dependencies/FourBaseTwoExhaustiveReturn.lean.txt"],
    peer248:files["dependencies/FourBaseTwoExhaustiveReturn_GENUINE_REVIEW.json"],
    reflected:files["dependencies/HeadTenTransientReflectedCarries.lean.txt"],
    reflectedAdmission:files["dependencies/HeadTenTransientReflectedCarries_ACTUAL_ADMISSION.json"],
    reused:reuse.exact_helper_copies.map(r=>({name:r.name,source:r.exact_text,origin:r.origin,new_credit:r.new_credit})),
    rawPreimage:reuse.raw_step.complete_before,rawCurrent:reuse.raw_step.complete_after,rawDelta:reuse.raw_step
  });
}
