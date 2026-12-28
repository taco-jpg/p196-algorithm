function runSaved(checkerRaw, inputParts) {
  const raw=inputParts.join("");
  const input=JSON.parse(raw);
  return new Function(checkerRaw+"\nreturn runExtraction;")()(input);
}
