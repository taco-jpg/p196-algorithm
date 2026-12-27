function parseFwdTree(sources) {
 const definitions=new Map();
 for(const source of sources){const re=/^def (leaf\d+|fset) : CodeTree := ([\s\S]*?)(?=\n\n|$)/gm;let m;while((m=re.exec(source))!==null)definitions.set(m[1],m[2]);}
 const cache=new Map();
 function named(name){if(cache.has(name))return cache.get(name);const body=definitions.get(name);if(body===undefined)throw Error("Unknown tree "+name);const tokens=body.match(/\.node|\.empty|leaf\d+|\d+|[()]/g)||[];let pos=0;
  function parse(){const t=tokens[pos++];if(t==="("){const q=parse();if(tokens[pos++]!==")")throw Error("Tree closing token");return q;}if(t===".empty")return null;if(t===".node"){const key=Number(tokens[pos++]),rank=Number(tokens[pos++]);return{key,rank,left:parse(),right:parse()};}if(/^leaf\d+$/.test(t||""))return named(t);throw Error("Tree token "+t);}
  const tree=parse();if(pos!==tokens.length)throw Error("Tree trailing tokens");cache.set(name,tree);return tree;
 }
 const root=named("fset"),keys=[];function valid(t,lo,hi){if(t===null)return;if(!(lo<t.key&&t.key<hi)||t.rank!==0)throw Error("Bad ordered rank-zero tree");valid(t.left,lo,t.key);keys.push(t.key);valid(t.right,t.key,hi);}valid(root,-Infinity,Infinity);
 if(keys.length!==4194||new Set(keys).size!==4194)throw Error("Expected4194keys");
 return{root,keys,lookup(code){let t=root;while(t){if(code<t.key)t=t.left;else if(t.key<code)t=t.right;else return t.rank;}return null;}};
}