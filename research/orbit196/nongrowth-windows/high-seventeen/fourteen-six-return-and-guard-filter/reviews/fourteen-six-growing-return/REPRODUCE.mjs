export function reproduce(checker, inputParts) {
  const raw = inputParts.join("");
  const input = JSON.parse(raw);
  const {H} = new Function(input.records.utilities.raw + "return {H};")();
  const expectedInput = {bytes:339320,sha256:"596e5548c344985663ab7b2e122943ff4b4d272dc266001d5913ee6e7ba46af6",git_blob:"dd33822a77cb9da6d561e39493d8de56aa0b7d42"};
  const expectedChecker = {bytes:23856,sha256:"ce1517217c9564af322d2a950331eb546fea44227366595a8a1ee308ef9a2cc8",git_blob:"3b0178de0c5acd81dc3d0456bf1d566fd2ffd280"};
  if (JSON.stringify(H.textPin(raw)) !== JSON.stringify(expectedInput)) throw Error("complete input pin mismatch");
  if (JSON.stringify(H.textPin(checker)) !== JSON.stringify(expectedChecker)) throw Error("checker pin mismatch");
  const report = new Function("input",checker)(input);
  return JSON.stringify(report,null,2)+"\n";
}
