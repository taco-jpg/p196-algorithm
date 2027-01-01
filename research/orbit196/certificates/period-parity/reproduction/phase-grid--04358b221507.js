function evaluatePhaseMidpointGrid() {
  const phase = [7, 5, 1, 2, 4, 8];
  const rows = [];
  for (let n = 0; n < 6; ++n) {
    for (let p = 0; p < 6; ++p) {
      const values = [phase[n], phase[(n+p)%6], phase[(n+2*p)%6]];
      const residue = ((values[0]+values[2]-2*values[1])%9+9)%9;
      if ((residue === 0) !== (p%2 === 0)) throw new Error("phase midpoint mismatch");
      rows.push({nMod6:n,pMod6:p,values,secondDifferenceMod9:residue});
    }
  }
  return {
    schema:"P196_LITERAL196_PHASE_MIDPOINT_GRID_V1",
    status:"EXACT_FINITE_JAVASCRIPT_ARITHMETIC_NOT_LEAN_EXECUTION",
    phase,
    completeCases:36,
    zeroSecondDifferencePeriodResidues:[0,2,4],
    nonzeroSecondDifferencePeriodResidues:[1,3,5],
    rows,
    qualification:"The 36 residue cases establish the finite phase calculation only. No actual orbit or Candidate certificate is computed."
  };
}
