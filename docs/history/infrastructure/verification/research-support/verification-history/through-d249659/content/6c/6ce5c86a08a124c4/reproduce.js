function reproduce(inputsText,checkerText,checksumText){
 const H=new Function(checksumText)(),expected={"inputs":{"bytes":1237401,"sha256":"49a071bacca0a687bdae2e3f082ae89274b0ac3d3065d1f3d35a789f527b62fb","git_blob":"f7138c51a4f05c503b517f19aad6ffa40cc88497"},"checker":{"bytes":18515,"sha256":"769e4895d371bc31b51578f1d1a17393b8703bf70f7629bc1931a70532353d26","git_blob":"29f6e744fdcce9bb92e08de0d40a419958be0951"},"checksum_helper":{"bytes":2886,"sha256":"d36434823f10ad53bb2a4964938a05fed1a368d7ce1f982b9f53d9ebdab02a4f","git_blob":"7d7b238906d71611d127b26f82e32e94647fed9b"},"actual":{"bytes":74391,"sha256":"57ec58cea8e14f13579755f8cbafec3e3fe672a0974289c8a92972388d7dca21","git_blob":"cb15f6d973cf60e3a24ff3d530e08faef8dec4f3"}};
 for(const[label,text]of [["inputs",inputsText],["checker",checkerText],["checksum_helper",checksumText]]){
  const p=H.pin(text);for(const k of["bytes","sha256","git_blob"])if(p[k]!==expected[label][k])throw Error("Pin mismatch "+label);
 }
 const result=new Function(checkerText)()(JSON.parse(inputsText),H),body=JSON.stringify(result,null,2)+"\n",pin=H.pin(body);
 for(const k of["bytes","sha256","git_blob"])if(pin[k]!==expected.actual[k])throw Error("Actual result mismatch");
 return {result,body,pin};
}
return reproduce;
