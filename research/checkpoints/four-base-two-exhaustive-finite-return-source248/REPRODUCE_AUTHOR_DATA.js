function reproduceSource248AuthorData(files) {
  const paths = ["tools/FINGERPRINT.js","tools/TYPE_PARSER.js","tools/DECLARATION_EXTRACTOR.js","AUTHOR_DATA_CHECK.js",
    "source/OneEightLow111FourBaseTwoExhaustiveReturn.lean","source/OneEightLow111FourBaseTwoExhaustiveReturnLiteralAudit.lean",
    "dependencies/SmallSurvivorSuccessor.lean.txt","dependencies/FourLowerFiniteExit.lean.txt","dependencies/FourBaseTwoLowerOne.lean.txt",
    "dependencies/FourBaseTwoEighteenReturn.lean.txt","dependencies/FourBaseTwoMiddleReturn.lean.txt",
    "dependencies/HeadTenTransientReflectedCarries.lean.txt","dependencies/HeadTenTransientReflectedCarries_ACTUAL_ADMISSION.json",
    "dependencies/FourBaseTwoEighteenReturn_GENUINE_REVIEW.json","dependencies/FourBaseTwoMiddleReturn_GENUINE_REVIEW.json"];
  for (const path of paths) if (typeof files[path] !== "string") throw Error("Missing whole body: " + path);
  const verify=(0,eval)(files["tools/FINGERPRINT.js"]+"\n"+files["tools/TYPE_PARSER.js"]+"\n"+
    files["tools/DECLARATION_EXTRACTOR.js"]+"\n"+files["AUTHOR_DATA_CHECK.js"]+"\nverifySource248;");
  return verify({
    source:files["source/OneEightLow111FourBaseTwoExhaustiveReturn.lean"],
    audit:files["source/OneEightLow111FourBaseTwoExhaustiveReturnLiteralAudit.lean"],
    source228:files["dependencies/SmallSurvivorSuccessor.lean.txt"],
    source242:files["dependencies/FourLowerFiniteExit.lean.txt"],
    source244:files["dependencies/FourBaseTwoLowerOne.lean.txt"],
    source246:files["dependencies/FourBaseTwoEighteenReturn.lean.txt"],
    source247:files["dependencies/FourBaseTwoMiddleReturn.lean.txt"],
    reflected:files["dependencies/HeadTenTransientReflectedCarries.lean.txt"],
    reflectedAdmission:files["dependencies/HeadTenTransientReflectedCarries_ACTUAL_ADMISSION.json"],
    peer246:files["dependencies/FourBaseTwoEighteenReturn_GENUINE_REVIEW.json"],
    peer247:files["dependencies/FourBaseTwoMiddleReturn_GENUINE_REVIEW.json"]
  });
}
