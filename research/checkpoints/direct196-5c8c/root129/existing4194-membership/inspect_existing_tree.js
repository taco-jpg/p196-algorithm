function inspectForward(data,queries){
 const definitions={};for(const source of data)for(const m of source.matchAll(/^def (leaf\d+|fset)\s*:\s*CodeTree\s*:=\s*([^\n]+)/gm))definitions[m[1]]=m[2].trim();
 const parsed={},stack=new Set();
 function tree(name){if(name in parsed)return parsed[name];if(stack.has(name)||!definitions[name])throw Error("definition "+name);stack.add(name);const tokens=definitions[name].match(/\.node|\.empty|leaf\d+|\d+|[()]/g);let at=0;
 function node(){const t=tokens[at++];if(t==="("){const n=node();if(tokens[at++]!==")")throw Error("paren");return n;}if(t===".empty")return null;if(t===".node"){const key=Number(tokens[at++]),rank=Number(tokens[at++]),left=node(),right=node();return{key,rank,left,right};}if(/^leaf\d+$/.test(t))return tree(t);throw Error("token "+t);}
 const root=node();if(at!==tokens.length)throw Error("trailing "+name);stack.delete(name);parsed[name]=root;return root;
 }
 const root=tree("fset"),keys=[];function walk(n){if(!n)return;walk(n.left);keys.push(n.key);walk(n.right);}walk(root);
 function lookup(word){const key=word.reduce((v,d)=>19*v+d,1),path=[];let n=root;while(n){path.push(n.key);if(key===n.key)return{word,key,value:n.rank,path};n=key<n.key?n.left:n.right;}return{word,key,value:null,path};}
 return{definition_count:Object.keys(definitions).length,key_count:keys.length,unique_count:new Set(keys).size,strictly_sorted:keys.every((x,i)=>!i||keys[i-1]<x),results:queries.map(lookup),new_closure_computation:false,native_actions:0};
}
