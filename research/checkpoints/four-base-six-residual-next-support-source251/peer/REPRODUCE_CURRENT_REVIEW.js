function reproduceCurrent251Review(candidateBodies, reviewBodies) {
  const H=(0,eval)(reviewBodies["tools/REVIEW_FINGERPRINT.js"]+"\n({fingerprint})");
  const contracts=(0,eval)(reviewBodies["CURRENT_CONTRACT_CHECKER.js"]+"\nreviewSource251")(candidateBodies,H.fingerprint);
  const arithmetic=(0,eval)(reviewBodies["CURRENT_SCALAR_CHECKER.js"]+"\nindependentlyCheck251Scalar")();
  return {contracts,arithmetic};
}
// Pure DATA recipe only. No tool calls, source compilation, helper installation,
// provider restoration, branch writes, old suite or author checker is invoked.

