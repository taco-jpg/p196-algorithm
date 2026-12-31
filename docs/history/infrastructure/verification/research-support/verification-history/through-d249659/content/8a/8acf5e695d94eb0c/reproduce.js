function reproduce(inputsText,checkerText,checksumText){
 const H=new Function(checksumText)(),expected={"inputs":{"bytes":787953,"sha256":"947111e79193b9eb7cc781482019a1a25bdedd591306339157c72818c4f36819","git_blob":"2def5f146a99da4cb4228058a9159a4496074573"},"checker":{"bytes":17218,"sha256":"9620a2081c9f69632ea416936a361237438e12716864b8c4a93108fe9dcbb5aa","git_blob":"f6d8105ef75c2e957012bb5d89db39691fd272ae"},"checksum_helper":{"bytes":2886,"sha256":"d36434823f10ad53bb2a4964938a05fed1a368d7ce1f982b9f53d9ebdab02a4f","git_blob":"7d7b238906d71611d127b26f82e32e94647fed9b"},"actual":{"bytes":69874,"sha256":"acabb44d6934039e59378fc0dca14102242282aba3ba5ebc9f6a3c20582139af","git_blob":"f5523ea6658d95a9df5290d1d453a5c1d971f7ec"}};
 for(const[label,text]of [["inputs",inputsText],["checker",checkerText],["checksum_helper",checksumText]]){
  const p=H.pin(text);for(const k of["bytes","sha256","git_blob"])if(p[k]!==expected[label][k])throw Error("Exact identity mismatch "+label);
 }
 const result=new Function(checkerText)()(JSON.parse(inputsText),H),body=JSON.stringify(result,null,2)+"\n",pin=H.pin(body);
 for(const k of["bytes","sha256","git_blob"])if(pin[k]!==expected.actual[k])throw Error("Actual result mismatch");
 return {result,body,pin};
}
return reproduce;
