function parseTree(expr, leaves){
 const tokens=expr.match(/\.node|\.empty|leaf\d+|\d+|\(|\)/g)||[];let at=0;
 function go(){const t=tokens[at++];if(t==="("){const v=go();if(tokens[at++]!==")")throw Error("paren");return v;}if(t===".empty")return null;if(t?.startsWith("leaf")){if(!(t in leaves))throw Error("leaf "+t);return leaves[t];}if(t===".node"){const key=Number(tokens[at++]),rank=Number(tokens[at++]);const left=go(),right=go();return {key,rank,left,right};}throw Error("token "+t);}
 const out=go();if(at!==tokens.length)throw Error("trailing");return out;
}
function originalLookup(tree, word){
 const code=word.reduce((a,d)=>19*a+d,1),path=[];let n=tree;
 while(n){path.push(n.key);if(code===n.key)return {word,code,path,result:{some:n.rank}};n=code<n.key?n.left:n.right;}
 return {word,code,path,result:null};
}