function reproduce(inputsText,checkerText,checksumHelperText){
 const H=new Function(checksumHelperText)();
 const expected={"inputs":{"bytes":944709,"sha256":"50e65b7a5e608f738811e1ae98e4db102dfdea3b8763f53d89ecf1406b1aa6c3","git_blob":"c20acc32cdf3f18d5e608f0d95ac15768d19f0c2"},"checker":{"bytes":29429,"sha256":"53f0a2aeceed29855612d3d978ebd16894cbba9d8b9d2329c0ed314c0e790ced","git_blob":"33e39ec51f09600b5b2a2a1062c037500bb61e80"},"checksum_helper":{"bytes":2886,"sha256":"d36434823f10ad53bb2a4964938a05fed1a368d7ce1f982b9f53d9ebdab02a4f","git_blob":"7d7b238906d71611d127b26f82e32e94647fed9b"},"actual_result":{"bytes":106856,"sha256":"b2fd60e2a973f3801721c41663c24e613753b68179d3c00161592cbea767294f","git_blob":"3bb78a94a1ec5f76bc7dedc2ef28bf52585c5db0"}};
 for(const [label,text]of [["inputs",inputsText],["checker",checkerText],["checksum_helper",checksumHelperText]]){
  const p=H.pin(text);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==expected[label][k])throw Error("Exact input identity mismatch: "+label);
 }
 const result=new Function(checkerText)()(JSON.parse(inputsText),H);
 const output=JSON.stringify(result,null,2)+"\n",p=H.pin(output);
 for(const k of ["bytes","sha256","git_blob"])if(p[k]!==expected.actual_result[k])throw Error("Reproduction result mismatch");
 return {result,exact_result_text:output,pin:p};
}
return reproduce;
