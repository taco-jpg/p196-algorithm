function reproduce(files){
 const J=x=>JSON.stringify(x,null,2)+"\n";
 const first=new Function(files["PEER_CHECK.js"]+";return review;")()(JSON.parse(files["PEER_INPUT.json"]));
 if(J(first)!==files["history/FIRST_REPORT_UNRESOLVED.json"])throw Error("First report differs");
 const targeted=new Function(files["RESOLUTION_CHECK.js"]+";return resolve;")()(JSON.parse(files["RESOLUTION_INPUT.json"]));
 if(J(targeted)!==files["RESOLUTION_REPORT.json"])throw Error("Targeted report differs");
 const final=new Function(files["ASSEMBLE_REPORT.js"]+";return assemble;")()(JSON.parse(files["ASSEMBLY_INPUT.json"]));
 if(J(final)!==files["PEER_REPORT.json"])throw Error("Final report differs");
 return final;
}
