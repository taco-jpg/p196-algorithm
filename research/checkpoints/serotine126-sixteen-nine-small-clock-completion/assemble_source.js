function assembleSixteenClock(A){
  const source=A.header+A.reused_helpers.join("\n\n")+"\n\n"+A.new_helpers+"\n\n"+
    "theorem "+A.guard_name+A.raw_guard+":= by\n"+A.guard_proof+"\n\n"+
    "theorem "+A.full_name+A.raw_full+":= by\n"+A.full_proof+"\n\n"+
    "#print axioms "+A.module+"."+A.guard_name+"\n#print axioms "+A.module+"."+A.full_name+"\n\nend "+A.module+"\n";
  const audit="import "+A.module+"\n\nopen DecimalDigits FoldedDecimal Lychrel196\nset_option autoImplicit false\nset_option Elab.async false\n\n"+
    "example"+A.raw_guard+":= by\n  exact "+A.module+"."+A.guard_name+" k W d hcanon hW h0\n\n"+
    "example"+A.raw_full+":= by\n  exact "+A.module+"."+A.full_name+" k W u d hcanon hW hu h0 h1 h2\n\n"+
    "#print axioms "+A.module+"."+A.guard_name+"\n#print axioms "+A.module+"."+A.full_name+"\n";
  return {source,audit};
}