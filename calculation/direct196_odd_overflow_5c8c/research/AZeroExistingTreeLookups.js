// Read-only point lookups in the existing Agent124.FwdW3 source tree.
// Usage: node AZeroExistingTreeLookups.js REPOSITORY_ROOT
import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
const root=process.argv[2];
if(!root)throw new Error("repository root required");
const expected={
  "lean/P196/Agent124ForwardInvariant/A124W3Data000.lean": "a187a2ca29a66df8b9c0946d13723c4afa374835651cd46b790932296718a7d6",
  "lean/P196/Agent124ForwardInvariant/A124W3Data001.lean": "4cfd2e35e2983b66b6671ca070975994ed5022237fbcd29dd9316b75ec73aeae",
  "lean/P196/Agent124ForwardInvariant/A124W3Tree.lean": "c6c129d427e2b87fa3a17ed5951d3918ec5c33def5e8bac2599a3f8f7c81d0a6"
};
const defs={};
for(const [rel,want] of Object.entries(expected)){
 const bytes=fs.readFileSync(path.join(root,rel));
 const got=crypto.createHash("sha256").update(bytes).digest("hex");
 if(got!==want)throw new Error("source pin mismatch: "+rel);
 const s=bytes.toString("utf8");
 for(const m of s.matchAll(/def (leaf\d+|fset)\s*:\s*CodeTree\s*:=\s*([\s\S]*?)(?=\n(?:\/--|def |end |#)|$)/g))defs[m[1]]=m[2].trim();
}
function parseDefinitions(defs) {
  const cache = {};
  function parse(name) {
    if (Object.prototype.hasOwnProperty.call(cache,name)) return cache[name];
    const tokens = defs[name].match(/\.node|\.empty|leaf\d+|[()]|\d+/g);
    let i=0;
    function term() {
      const t=tokens[i++];
      if(t==="("){const q=term();if(tokens[i++]!==")")throw new Error("expected close");return q;}
      if(t===".empty")return null;
      if(t===".node"){const key=Number(tokens[i++]),rank=Number(tokens[i++]);return {key,rank,left:term(),right:term()};}
      if(/^leaf\d+$/.test(t))return parse(t);
      throw new Error("bad token "+t);
    }
    const q=term();if(i!==tokens.length)throw new Error("trailing tokens in "+name);
    cache[name]=q;return q;
  }
  return parse("fset");
}
function lookupWithPath(tree,key) {
  const path=[];let t=tree;
  while(t!==null){path.push(t.key);if(key<t.key)t=t.left;else if(t.key<key)t=t.right;else return {rank:t.rank,path};}
  return {rank:null,path};
}
const tree=parseDefinitions(defs);
const words=[[14,5,0],[14,14,0],[14,14,9],[7,2,10],[7,7,0],[3,13,9],[16,0,0],[16,9,9]];
const results=words.map(word=>{const code=word.reduce((a,d)=>19*a+d,1);return {word,code,...lookupWithPath(tree,code)};});
process.stdout.write(JSON.stringify({source_sha256:expected,results},null,2)+"\n");
