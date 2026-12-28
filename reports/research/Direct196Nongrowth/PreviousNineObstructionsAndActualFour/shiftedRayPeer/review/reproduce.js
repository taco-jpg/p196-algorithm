function reproduceShiftedNinePair(checkerRaw,inputRaw){
  const C=new Function(checkerRaw+"\nreturn {U,reviewShiftedNinePair};")();
  const expected={"checker":{"bytes":54087,"sha256":"80bbe9e30ef2e6705615dc6b3ac93fb9ebd6535171c6dfbaff6a0403c9a323ab","git_blob":"e15a804075a309727f8709dc2166931ec779a614"},"input":{"bytes":530564,"sha256":"11028066092d738d71b0e1782a76922704cdf07d564eb868d6dc5afb212cf38d","git_blob":"eed07bb4fdfcf0953462ea7876b1e6604ffc1cd0"},"report":{"bytes":299800,"sha256":"1bb5ce258750a0c331f439b6f50dde41d30be4359a60b6452843cac03b17ce76","git_blob":"f0636663afe5eb8afd882023726a6edd86cd7f02"}};
  const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  if(!same(C.U.pin(checkerRaw),expected.checker)||!same(C.U.pin(inputRaw),expected.input))throw Error("Immutable reviewer input mismatch");
  const raw=JSON.stringify(C.reviewShiftedNinePair(JSON.parse(inputRaw)),null,2)+"\n";
  if(!same(C.U.pin(raw),expected.report))throw Error("Independent report mismatch");
  return raw;
}
