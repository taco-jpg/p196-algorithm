function buildMirroredE17R2(original) {
  const path="ElevenFiveFourMirroredSeventeenNineIncoming.lean.txt";
  const before=original.files[path].content;
  const old="  all_goals first | decide | omega\n";
  const next="  all_goals unfold MirroredSeventeenRows\n"+old;
  if(before.split(old).length!==2)throw Error("Expected unique final finite-case tactic");
  return {source:before.replace(old,next),audit:original.files["ImportedAudit.lean.txt"].content,
    delta:{before:old,after:next,count:1,inserted_line:"  all_goals unfold MirroredSeventeenRows\n",
      public_statement_changed:false,public_proof_changed:false,full_audit_changed:false}};
}
