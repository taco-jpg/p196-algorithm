function parseCodeTreeExpr(s){
 const tokens=s.match(/\.node|\.empty|leaf\d+|\d+|[()]/g)||[];let at=0;
 function read(){const token=tokens[at++];if(token===".empty")return{kind:"empty"};if(/^leaf\d+$/.test(token||""))return{kind:"ref",name:token};if(token!=="("||tokens[at++]!==".node")throw Error("Bad tree token at "+(at-1));const key=Number(tokens[at++]),rank=Number(tokens[at++]);if(!Number.isSafeInteger(key)||!Number.isSafeInteger(rank))throw Error("Bad numeral");const left=read(),right=read();if(tokens[at++]!==")")throw Error("Bad close");return{kind:"node",key,rank,left,right};}
 const tree=read();if(at!==tokens.length)throw Error("Trailing tokens "+at+"/"+tokens.length);return tree;
}
function lookupCodeTree(tree,key,refs,trace=[]){
 if(tree.kind==="empty")return{rank:null,trace};
 if(tree.kind==="ref"){trace.push({ref:tree.name});if(!refs[tree.name])throw Error("Unread leaf "+tree.name);return lookupCodeTree(refs[tree.name],key,refs,trace);}
 trace.push({key:tree.key,rank:tree.rank,decision:key<tree.key?"left":key>tree.key?"right":"equal"});
 if(key===tree.key)return{rank:tree.rank,trace};
 return lookupCodeTree(key<tree.key?tree.left:tree.right,key,refs,trace);
}
function codeWord(w){return w.reduce((a,d)=>19*a+d,1);}

function inspectU164Coverage(inputs){
 const refs={leaf0009:parseCodeTreeExpr(inputs.leaf0009_expression)};
 const root=parseCodeTreeExpr(inputs.tree_expression),rows=[];
 for(let x=9;x<=18;x++)for(let y=0;y<=18;y++){
  const word=[1,6,4,x,y],key=codeWord(word);
  rows.push({x,y,word,key,...lookupCodeTree(root,key,refs)});
 }
 const nodes=[];function collect(t){if(t.kind==="node"){nodes.push({key:t.key,rank:t.rank});collect(t.left);collect(t.right);}else if(t.kind!=="empty")throw Error("Unexpected nested leaf reference");}collect(refs.leaf0009);
 for(const row of rows){const hits=nodes.filter(n=>n.key===row.key);if(hits.length>1)throw Error("Duplicate target key");if(row.rank!==(hits.length?hits[0].rank:null))throw Error("Lookup/direct node disagreement");}
 return{rows,double_check:{all190Agree:true,leafNodes:nodes.length},counts:{covered:rows.filter(r=>r.rank!==null).length,uncovered:rows.filter(r=>r.rank===null).length,max_rank:Math.max(...rows.filter(r=>r.rank!==null).map(r=>r.rank))}};
}
