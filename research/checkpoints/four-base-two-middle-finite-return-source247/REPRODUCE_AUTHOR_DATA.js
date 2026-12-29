function reproduceSource247AuthorData(files) {
  const needed = ["tools/FINGERPRINT.js","tools/TYPE_PARSER.js","tools/DECLARATION_EXTRACTOR.js","AUTHOR_DATA_CHECK.js",
    "source/OneEightLow111FourBaseTwoMiddleReturn.lean","source/OneEightLow111FourBaseTwoMiddleReturnLiteralAudit.lean",
    "dependencies/SmallSurvivorSuccessor.lean.txt","dependencies/FourLowerFiniteExit.lean.txt","dependencies/FourBaseTwoLowerOne.lean.txt",
    "dependencies/FourBaseTwoEighteenReturn.lean.txt","dependencies/LowerReturn.lean.txt",
    "dependencies/LowerReturn_ACTUAL_ADMISSION.json","dependencies/ORIGINAL_SOURCE_QUEUE.json","dependencies/ActualAncestorPhaseClosure.lean.txt"];
  for (const path of needed) if (typeof files[path] !== "string") throw Error("Missing whole body: " + path);
  const verify = (0,eval)(files["tools/FINGERPRINT.js"]+"\n"+files["tools/TYPE_PARSER.js"]+"\n"+
    files["tools/DECLARATION_EXTRACTOR.js"]+"\n"+files["AUTHOR_DATA_CHECK.js"]+"\nverifySource247;");
  return verify({
    source:files["source/OneEightLow111FourBaseTwoMiddleReturn.lean"],
    audit:files["source/OneEightLow111FourBaseTwoMiddleReturnLiteralAudit.lean"],
    source228:files["dependencies/SmallSurvivorSuccessor.lean.txt"],
    source242:files["dependencies/FourLowerFiniteExit.lean.txt"],
    source244:files["dependencies/FourBaseTwoLowerOne.lean.txt"],
    source246:files["dependencies/FourBaseTwoEighteenReturn.lean.txt"],
    lowerReturn:files["dependencies/LowerReturn.lean.txt"],
    lowerAdmission:files["dependencies/LowerReturn_ACTUAL_ADMISSION.json"],
    sourceQueue:files["dependencies/ORIGINAL_SOURCE_QUEUE.json"],
    phase:files["dependencies/ActualAncestorPhaseClosure.lean.txt"]
  });
}
