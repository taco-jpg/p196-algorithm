function prepareConcrete21Search(data,positives,twentyOne,extraNegatives){
 const negMap=new Map();for(const w of data.oldNegativeHeads){const key=JSON.stringify([w.pairs,w.center]);if(!negMap.has(key))negMap.set(key,{pairs:w.pairs,center:w.center,provenance:"retained finite negative"});}
 for(const w of [{pairs:[6,14],center:18},...extraNegatives]){const key=JSON.stringify([w.pairs,w.center]);if(!negMap.has(key))negMap.set(key,{...w,provenance:"accepted old candidate negative or newly computed finite bad chain, explicitly distinguished in input manifest"});}
 const old=twentyOne.closure_edge;
 const implications=[
 {input:{pairs:old.source[0],center:old.source[1]===null?null:2*old.source[1]},output:{pairs:old.target[0],center:old.target[1]===null?null:2*old.target[1]},provenance:"retained twenty-one-state closure edge"},
 {input:{pairs:[10,3,7],center:18},output:{pairs:[1,4,10,16],center:null},provenance:"new exact uniform-obstruction step"}
 ];
 const nodes=[{parent:-1,symbol:null}],children=[{}];
 function insert(w){let id=0;for(const q of w.pairs){if(children[id][q]===undefined){children[id][q]=nodes.length;nodes.push({parent:id,symbol:q});children.push({});}id=children[id][q];}return{...w,node:id,slot:w.center===null?0:w.center/2+1};}
 const ps=positives.map(insert),ns=[...negMap.values()].map(insert),es=implications.map(e=>({...e,input:insert(e.input),output:insert(e.output)}));
 return {states:21,alphabet:19,terminalSlots:11,nodes,positives:ps,negatives:ns,implications:es,globalBadPolicy:"Exact all-width reachability for all coefficients<=9 and for leading11 with coefficients in{0,11}. No trajectory safety is inferred."};
}