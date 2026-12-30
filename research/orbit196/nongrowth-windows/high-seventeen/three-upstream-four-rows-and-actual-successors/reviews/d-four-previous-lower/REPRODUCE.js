function reproduce(checkerRaw,inputRaw){
  const run=new Function(checkerRaw+"\nreturn reviewElevenFourPreviousTen;")();
  return JSON.stringify(run(JSON.parse(inputRaw)),null,2)+"\n";
}
