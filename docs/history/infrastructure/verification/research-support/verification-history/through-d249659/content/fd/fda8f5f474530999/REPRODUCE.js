function reproduceWzeroConsumerPeer(checkerText, inputText) {
  const input = JSON.parse(inputText);
  const H = new Function(input.hash_helper.body)();
  const expectedChecker = "19cba4c6106c2a7e93221c95f2fed362a62c908f";
  const expectedInput = "bb302b594d9d09b565e925814c0285523f22e9f3";
  if (H.pin(checkerText).git_blob !== expectedChecker) throw Error("Checker identity mismatch");
  if (H.pin(inputText).git_blob !== expectedInput) throw Error("Input identity mismatch");
  return new Function(checkerText)()(input);
}
return reproduceWzeroConsumerPeer;
