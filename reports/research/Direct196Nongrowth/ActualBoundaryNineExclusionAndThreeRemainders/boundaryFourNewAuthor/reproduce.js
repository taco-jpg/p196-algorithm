function reproduce(F){
const D=JSON.parse(F["build/input.json"]),R=new Function(F["build/builder.js"]+";return build;")()(D);
for(const[k,path]of Object.entries({ownerSource:"sources/P196/Direct196Nongrowth/ElevenGrandparentGrowth.lean",ownerAudit:"audit/ElevenGrandparentGrowth.lean",source:"sources/P196/Direct196Nongrowth/BoundaryFourInverseRows.lean",audit:"audit/BoundaryFourInverseRows.lean"}))if(R[k]!==F[path])throw Error(k+" differs");
const A=JSON.parse(F["author/input.json"]),report=new Function(F["author/checker.js"]+";return review;")()(A);
if(JSON.stringify(report,null,2)+"\n"!==F["author/report.json"])throw Error("report differs");
return{outputs:R,report};}
