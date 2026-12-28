function reproduce(inputText, checkerText) {
  const input = JSON.parse(inputText);
  const run = new Function("return (" + checkerText + ")")();
  return JSON.stringify(run(input), null, 2) + "\n";
}
