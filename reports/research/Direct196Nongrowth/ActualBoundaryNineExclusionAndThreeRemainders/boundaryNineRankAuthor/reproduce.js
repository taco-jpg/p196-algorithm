function reproduce(F){
 const B=JSON.parse(F["build/input.json"]);
 const built=new Function(F["build/builder.js"]+";return build;")()(B);
 if(built.source!==F["sources/P196/Direct196Nongrowth/BoundaryNineRankReuse.lean"])throw Error("source mismatch");
 if(built.audit!==F["audit/ImportedAudit.lean"])throw Error("audit mismatch");
 const D=JSON.parse(F["author/input.json"]);
 const report=new Function(F["author/checker.js"]+";return review;")()(D);
 if(JSON.stringify(report,null,2)+"\n"!==F["author/report.json"])throw Error("report mismatch");
 return{source:built.source,audit:built.audit,report};
}
