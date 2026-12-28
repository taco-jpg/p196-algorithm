/* Packaging-only reproduction. Supply the exact archived builder and input texts. No tool, process, queue, network, Lean, or native operation is performed by this function. */
function reproduceInactive190(builderText, inputText) {
  const api = new Function(builderText + "\nreturn { H, U, buildInactiveDirect190 };")();
  const expectedBuilder = {"bytes":24555,"sha256":"6612aeb894caa835a5421fca5d70cf3a302a8487f90ef65be2ed5f6fa27a8f0a","git_blob":"92d80e033a60ddf6c4d17dd7e9a79d89e9c39b65"};
  const expectedInput = {"bytes":231633,"sha256":"20c779a9073a0a1af78d2f3351baf23e31767e32db2b71226aa6d06a4cf6eae5","git_blob":"35d73a350e424fa5c8df0bc7aef7077f14674ce6"};
  function exactPin(text, expected, label) {
    if (JSON.stringify(api.H.textPin(text)) !== JSON.stringify(expected)) throw new Error(label + " pin mismatch");
  }
  exactPin(builderText, expectedBuilder, "builder");
  exactPin(inputText, expectedInput, "input");
  const first = api.buildInactiveDirect190(inputText);
  const second = api.buildInactiveDirect190(inputText);
  const firstRaw = api.U.json(first);
  const secondRaw = api.U.json(second);
  if (firstRaw !== secondRaw) throw new Error("complete packaging outputs differ");
  exactPin(firstRaw, {"bytes":643118,"sha256":"0d155179a1c2fc2f0e055c9bf33a9b6cfd87536fb14d138c55b5454cca307103","git_blob":"8e982ce3dfc7eeef708f50b848d6bd50d7b9bcb9"}, "whole computed packaging output");
  for (const file of first.files) exactPin(file.raw, file.pin, file.path);
  return { output: first, raw: firstRaw, two_complete_outputs_identical: true };
}
