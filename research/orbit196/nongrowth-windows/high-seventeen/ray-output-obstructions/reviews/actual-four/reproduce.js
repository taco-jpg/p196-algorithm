function reproduceSevenFourActualPair(checkerRaw,inputRaw){
  const C=new Function(checkerRaw+"\nreturn {U,reviewSevenFourActualPair};")();
  const expected={"checker":{"bytes":72516,"sha256":"2da6cfdcba7c73cdf14d8fd30156fb82027ba40949244e4d4da7526022ce84b7","git_blob":"cb8dbfcf460fd010ea6ee0284198d0ab2664678d"},"input":{"bytes":2944305,"sha256":"6069964be977759bddd816624aca870eadf70e63433047bc28dfebaa9b1668b0","git_blob":"4a2cc2e695a98bc6d6bbecb43f6ca5fce6747d75"},"report":{"bytes":428298,"sha256":"6331f473a1932a861f401a1b416ecfee988d1495bb71587c89dafddc735140eb","git_blob":"1781707b554b71dd543702709bfe418c8cca134d"}};
  const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  if(!same(C.U.pin(checkerRaw),expected.checker)||!same(C.U.pin(inputRaw),expected.input))throw Error("Immutable independent input mismatch");
  const first=JSON.stringify(C.reviewSevenFourActualPair(JSON.parse(inputRaw)),null,2)+"\n";
  const second=JSON.stringify(C.reviewSevenFourActualPair(JSON.parse(inputRaw)),null,2)+"\n";
  if(first!==second||!same(C.U.pin(first),expected.report))throw Error("Independent report mismatch");
  return first;
}
