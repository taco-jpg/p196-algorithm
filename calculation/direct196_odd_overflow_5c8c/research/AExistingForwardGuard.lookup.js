function lookupExistingTree(sources, words) {
 const defs = new Map();
 for(const source of sources){
  for(const m of source.matchAll(/^def (leaf\d+|fset) : CodeTree := (.+)$/gm)){
   const text=m[2], tokens=text.match(/\.node|\.empty|leaf\d+|\d+|[()]/g)||[];
   if(text.replace(/\.node|\.empty|leaf\d+|\d+|[()]/g,"").trim())throw new Error("Unsupported tree syntax");
   let at=0;
   function term(){
    const t=tokens[at++];
    if(t==="("){const v=term();if(tokens[at++]!==")")throw new Error("Missing close");return v;}
    if(t===".empty")return null;
    if(t===".node"){const key=Number(tokens[at++]),rank=Number(tokens[at++]);return {key,rank,left:term(),right:term()};}
    if(defs.has(t))return defs.get(t);
    throw new Error("Unknown tree token "+t);
   }
   const tree=term();if(at!==tokens.length)throw new Error("Unused tree tokens");defs.set(m[1],tree);
  }
 }
 const root=defs.get("fset");if(!root)throw new Error("Missing fset");
 function count(t){return t?1+count(t.left)+count(t.right):0;}
 const results=words.map(word=>{
  const code=word.reduce((n,a)=>19*n+a,1),path=[];let t=root;
  while(t){path.push(t.key);if(code<t.key)t=t.left;else if(t.key<code)t=t.right;else return {word,code,result:{some:t.rank},path};}
  return {word,code,result:null,path};
 });
 return {keys:count(root),results};
}

if (typeof require !== 'undefined' && require.main === module) {
 const fs=require('fs'); const base='lean/P196/Agent124ForwardInvariant/';
 console.log(JSON.stringify(lookupExistingTree(['A124W3Data000.lean','A124W3Data001.lean','A124W3Tree.lean'].map(n=>fs.readFileSync(base+n,'utf8')),[[16,0,4],[16,0,13],[16,9,13]]),null,2));
}
