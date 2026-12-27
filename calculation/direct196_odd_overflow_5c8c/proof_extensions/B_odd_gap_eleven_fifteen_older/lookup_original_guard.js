function makeOriginalFwdW3Lookup(references){
 const defs=new Map();for(const file of ["A124W3Data000.lean.txt","A124W3Data001.lean.txt","A124W3Tree.lean.txt"]){
  for(const m of references[file].matchAll(/def\s+(leaf\d{4}|fset)\s*:\s*CodeTree\s*:=\s*([^\n]+)/g))defs.set(m[1],m[2]);
 }
 const built=new Map();function tree(name){
  if(built.has(name))return built.get(name);const body=defs.get(name);if(body===undefined)throw Error("missing CodeTree "+name);
  const tokens=body.match(/\.node|\.empty|leaf\d{4}|\(|\)|\d+/g);let pos=0;
  function expr(){const token=tokens[pos++];if(token==="("){const t=expr();if(tokens[pos++]!==")")throw Error("CodeTree parenthesis");return t;}if(token===".empty")return null;if(token.startsWith("leaf"))return tree(token);if(token!==".node")throw Error("CodeTree token");return{key:Number(tokens[pos++]),rank:Number(tokens[pos++]),left:expr(),right:expr()};}
  const t=expr();if(pos!==tokens.length)throw Error("CodeTree extra tokens");built.set(name,t);return t;
 }
 const root=tree("fset"),lookup=w=>{const code=w.reduce((c,x)=>19*c+x,1),path=[];let t=root;while(t){path.push(t.key);if(code<t.key)t=t.left;else if(code>t.key)t=t.right;else return{code,rank:t.rank,path};}return{code,rank:null,path};};

return lookup;
}
