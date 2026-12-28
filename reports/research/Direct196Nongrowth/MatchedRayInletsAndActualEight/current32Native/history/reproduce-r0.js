async function reproduce(loadBlob){
 const checker=await loadBlob("179bfad3a979b7209ed5f6d9b2dd3b17c819292a");
 const input=await loadBlob("8ddbee18ba3c0115598f0c63b4b51358ed57228f");
 const {U,checkMatchedEightInactive}=new Function(checker+"\\nreturn {U,checkMatchedEightInactive};".replace("\\\\n","\\n"))();
 const pins={"checker":{"bytes":19452,"sha256":"61b2b88bef4f414f5b462219c6b26d389e2ea34a1d7305df9f7e4bc3b614a387","git_blob":"179bfad3a979b7209ed5f6d9b2dd3b17c819292a","created":true,"whole_readback":true},"input":{"bytes":1045686,"sha256":"a7498d3e898a799d183280dc36c585846ad2219e9be83f6c69b65bb85cd526cc","git_blob":"8ddbee18ba3c0115598f0c63b4b51358ed57228f","created":true,"whole_readback":true},"report":{"bytes":14909,"sha256":"89418459960f2387fb77a9654b6c0fc3f3439ae420d8efd633a76c7f9537e7cb","git_blob":"41453781a4ffe058da7917e3ac26ef88f1fd67dd","created":true,"whole_readback":false}};
 for(const[k,raw]of [["checker",checker],["input",input]]){const p=U.pin(raw);for(const x of ["bytes","sha256","git_blob"])if(p[x]!==pins[k][x])throw Error("Input identity "+k+" "+x);}
 const a=JSON.stringify(checkMatchedEightInactive(JSON.parse(input)),null,2)+"\n";
 const b=JSON.stringify(checkMatchedEightInactive(JSON.parse(input)),null,2)+"\n";
 if(a!==b)throw Error("Whole reports differ");
 const p=U.pin(a);for(const x of ["bytes","sha256","git_blob"])if(p[x]!==pins.report[x])throw Error("Report identity "+x);
 return a;
}
