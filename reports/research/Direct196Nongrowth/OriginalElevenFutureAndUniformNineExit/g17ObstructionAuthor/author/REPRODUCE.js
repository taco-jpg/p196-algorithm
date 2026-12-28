function reproduce(inputText, checkerText) {
  const input=JSON.parse(inputText);
  const check=new Function("return ("+checkerText+")")();
  return JSON.stringify(check(input),null,2)+"\n";
}
