return function(INPUT){
 const words=INPUT.emptyTargets,list=a=>"["+a.join(", ")+"]";
 if(words.length!==5||INPUT.sourceBlueprint.split("@@TREE@@").length!==2)throw Error("five-tree scope");
 const code=w=>w.reduce((a,d)=>19*a+d,1),ordered=words.slice().sort((a,b)=>code(a)-code(b));
 if(JSON.stringify(ordered)!==JSON.stringify(words))throw Error("saved target order");
 function tree(ws){if(!ws.length)return"RankTree.empty";const m=Math.floor(ws.length/2),w=ws[m];return"(RankTree.node (wordCode "+list(w)+") "+list(w)+" 0 "+tree(ws.slice(0,m))+" "+tree(ws.slice(m+1))+")";}
 const treeText=tree(words),source=INPUT.sourceBlueprint.replace("@@TREE@@","  "+treeText);
 return{source,audit:INPUT.auditBlueprint,module:"P196.Direct196Nongrowth.TwoLowJSixEmptyRank",publicArities:[0,2,6,8,8],nodeCount:5,words,wordCodes:words.map(code),allRanks:0,status:"SOURCE_ONLY_UNCOMPILED"};
};