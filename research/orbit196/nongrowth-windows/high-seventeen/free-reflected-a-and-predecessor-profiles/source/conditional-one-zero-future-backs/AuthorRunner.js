function runSavedAuthor(checkerRaw,parts) {
 const input=JSON.parse(parts.join(""));
 return new Function(checkerRaw+"\nreturn authorGrowingOnePorts21;")()(input);
}
