function reproduceSource250(files) {
  const get=p=>{if(typeof files[p]!=="string")throw Error("missing exact body "+p);return files[p];};
  const ctx={
    source:get("source/OneEightLow111FourBaseSixFifteenExclusion.lean"),
    audit:get("source/OneEightLow111FourBaseSixFifteenExclusionLiteralAudit.lean"),
    source228:get("dependencies/SmallSurvivorSuccessor.lean.txt"),
    source242:get("dependencies/FourLowerFiniteExit_CURRENT.lean.txt"),
    audit242:get("dependencies/FourLowerFiniteExitLiteralAudit.lean.txt"),
    admission242:get("dependencies/FourLowerFiniteExit_ACTUAL_ADMISSION.json"),
    source244:get("dependencies/FourBaseTwoLowerOne.lean.txt"),
    source246:get("dependencies/FourBaseTwoEighteenReturn.lean.txt"),
    source247:get("dependencies/FourBaseTwoMiddleReturn.lean.txt"),
    source248:get("dependencies/FourBaseTwoExhaustiveReturn.lean.txt"),
    source249:get("dependencies/FourBaseSevenLowerSixReentry.lean.txt"),
    audit249:get("dependencies/FourBaseSevenLowerSixReentryLiteralAudit.lean.txt"),
    peer249:get("dependencies/FourBaseSevenLowerSixReentry_GENUINE_REVIEW.json"),
    source220:get("dependencies/OneEightLow111FifteenTenExclusion.lean.txt"),
    phase:get("dependencies/ActualAncestorPhaseClosure.lean.txt"),
    reflected:get("dependencies/HeadTenTransientReflectedCarries.lean.txt"),
    reflectedAdmission:get("dependencies/HeadTenTransientReflectedCarries_ACTUAL_ADMISSION.json"),
    reused:JSON.parse(get("REUSE_AND_PARENT_RETENTION.json")).reused_private_bodies
  };
  const program=get("tools/FINGERPRINT.js")+"\n"+get("tools/TYPE_PARSER.js")+"\n"+
    get("tools/DECLARATION_EXTRACTOR.js")+"\n"+get("AUTHOR_DATA_CHECK.js")+"\nverifySource250;";
  return (0,eval)(program)(ctx);
}
