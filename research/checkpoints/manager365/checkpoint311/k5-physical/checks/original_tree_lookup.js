function parseTrees(text) {
 const out={}; const re=/def\s+(\w+)\s*:\s*CodeTree\s*:=\s*/g;let m;
 while((m=re.exec(text))){
  const start=re.lastIndex,end=text.indexOf("\n\n",start);
  const expr=text.slice(start,end<0?text.length:end).trim();
  const ts=expr.match(/\.node|\.empty|leaf\d+|\d+|[()]/g)||[];let i=0;
  function rec(){if(ts[i]==="("){i++;const x=rec();if(ts[i++]!==")")throw Error("paren");return x;}
   const t=ts[i++];if(t===".empty")return null;if(/^leaf/.test(t))return {ref:t};
   if(t!==".node")throw Error("node "+t);const key=Number(ts[i++]),rank=Number(ts[i++]);return {key,rank,left:rec(),right:rec()};}
  out[m[1]]=rec();if(i!==ts.length)throw Error("trailing "+m[1]+" "+i+"/"+ts.length);
 }return out;
}
function treeLookup(root,leaves,key){
 let node=root,path=[];while(node){if(node.ref){path.push({ref:node.ref});node=leaves[node.ref];if(node===undefined)throw Error("missingref");continue;}
 path.push({key:node.key,rank:node.rank});if(key===node.key)return {result:{some:node.rank},path};
 node=key<node.key?node.left:node.right;}
 return {result:null,path};
}
