function readDefinitions(bodies) {
 const definitions = new Map();
 for (const [owner, body] of Object.entries(bodies)) {
  const re = /^def (leaf\d+|fset) : CodeTree := /gm;
  let m;
  while ((m = re.exec(body))) {
   const start = re.lastIndex;
   let depth = 0, stop = -1;
   for (let i=start;i<body.length;i++) {
    if (body[i] === "(") depth++;
    if (body[i] === ")" && --depth === 0) { stop=i+1; break; }
   }
   if (stop<0) throw Error("Unclosed stored expression " + m[1]);
   const expression=body.slice(start,stop);
   definitions.set(m[1],{owner,expression,tokens:expression.match(/\.node|\.empty|leaf\d+|\d+|[()]/g)});
  }
 }
 const memo = new Map();
 function parse(name) {
  if (memo.has(name)) return memo.get(name);
  const d=definitions.get(name); if(!d) throw Error("Unknown definition " + name);
  let p=0;
  function term() {
   const token=d.tokens[p++];
   if(token==="(") { const v=term(); if(d.tokens[p++]!==")")throw Error("Closing parenthesis"); return v; }
   if(token===".empty")return null;
   if(token===".node") { const key=Number(d.tokens[p++]),rank=Number(d.tokens[p++]); return {key,rank,left:term(),right:term()}; }
   if(/^leaf\d+$/.test(token))return parse(token);
   throw Error("Unexpected token " + token);
  }
  const value=term();if(p!==d.tokens.length)throw Error("Trailing stored tokens " + name);
  memo.set(name,value);return value;
 }
 return {root:parse("fset"),definitions};
}
function wordCode(word) { return word.reduce((a,d)=>19*a+d,1); }
function lookup(root,code) {
 const path=[];let node=root;
 while(node) {
  const comparison=code<node.key?"left":node.key<code?"right":"equal";
  path.push({key:node.key,rank:node.rank,comparison});
  if(comparison==="equal")return {value:{some:node.rank},path};
  node=comparison==="left"?node.left:node.right;
 }
 return {value:null,path};
}
