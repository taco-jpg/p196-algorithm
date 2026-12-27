function extendConcreteCorpus(corpus,edges){
 const c=JSON.parse(JSON.stringify(corpus)),children=Array.from({length:c.nodes.length},()=>({}));
 for(let i=1;i<c.nodes.length;i++)children[c.nodes[i].parent][c.nodes[i].symbol]=i;
 function insert(w){let id=0;for(const q of w.pairs){if(children[id][q]===undefined){children[id][q]=c.nodes.length;c.nodes.push({parent:id,symbol:q});children.push({});}id=children[id][q];}return{...w,node:id,slot:w.center===null?0:w.center/2+1};}
 for(const e of edges)c.implications.push({...e,input:insert(e.input),output:insert(e.output)});
 return c;
}