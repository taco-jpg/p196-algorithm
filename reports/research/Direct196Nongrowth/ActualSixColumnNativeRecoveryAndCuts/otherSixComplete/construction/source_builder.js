return function(INPUT){
 const result=JSON.parse(INPUT.savedResult.raw),list=a=>"["+a.join(", ")+"]";
 if(result.rows.length!==20||result.counts.parentEntries!==416)throw Error("saved result");
 if(INPUT.sourceBlueprint.split("@@ROWS@@").length!==2)throw Error("single insertion");
 const rows=result.rows.map(r=>"  ("+list(r.target)+", ["+r.predecessors.map(list).join(", ")+"])").join(",\n");
 return{source:INPUT.sourceBlueprint.replace("@@ROWS@@",rows),audit:INPUT.auditBlueprint,module:"P196.Direct196Nongrowth.TwoLowJSixPredecessors",publicArities:[0,3,4,4,4],counts:result.counts,emptyTargets:result.emptyTargets,status:"SOURCE_ONLY_UNCOMPILED"};
};