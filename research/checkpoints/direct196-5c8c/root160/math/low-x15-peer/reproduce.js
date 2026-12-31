/* Pure V8 reproduction of saved source/metadata checks.
 * No Lean/native, filesystem, network, provider proof or profile execution.
 * All text arguments must first match their packet pins.
 */
function runSavedPeer(checkerText, inputText, checksumText){
  const H=new Function(checksumText)();
  const I=JSON.parse(inputText);
  return new Function(checkerText)()(I,H);
}
return runSavedPeer;
