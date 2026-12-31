// Pure V8 reproduction of new u1 static/source/scalar peer; no Lean execution.
function reproduceU1Seventh(inputsText, checkerText, checksumText) {
 const H=new Function(checksumText)();
 if(H.pin(checksumText).git_blob!=="7d7b238906d71611d127b26f82e32e94647fed9b")throw Error("checksum helper");
 if(H.pin(inputsText).git_blob!=="a0383c9a5447a9f9fec74cdd7158fee305a4e5e4")throw Error("inputs");
 if(H.pin(checkerText).git_blob!=="c6322ac65a658d069cfe20e929b3c17d8205219b")throw Error("checker");
 return new Function(checkerText)()(JSON.parse(inputsText),H);
}
