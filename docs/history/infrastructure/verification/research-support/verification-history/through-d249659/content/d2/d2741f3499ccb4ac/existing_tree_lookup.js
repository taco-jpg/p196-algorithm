"use strict";
const definitions={};
for(const body of [B.data0,B.data1,B.tree]) {
 const matches=[...body.matchAll(/^def (leaf\d+|fset) : CodeTree := (.+)$/gm)];
 for(const m of matches) {
  const ts=m[2].match(/\.node|\.empty|leaf\d+|\d+|[()]/g);let i=0;
  function read(){const t=ts[i++];if(t===".empty")return null;
   if(/^leaf/.test(t))return {ref:t};
   if(t==="("){if(ts[i++]!==".node")throw Error("node");
    const key=Number(ts[i++]),value=Number(ts[i++]),left=read(),right=read();
    if(ts[i++]!==")")throw Error("close");return {key,value,left,right};}
   throw Error("token "+t);
  }
  const root=read();if(i!==ts.length)throw Error("trailing");definitions[m[1]]=root;
 }
}
function lookup(prefix){const key=6859+361*prefix[0]+19*prefix[1]+prefix[2],path=[];let n=definitions.fset;
 while(n){if(n.ref){path.push(n.ref);n=definitions[n.ref];if(n===undefined)throw Error("ref");continue}
 path.push(n.key);if(key===n.key)return {prefix,key,present:true,value:n.value,path};
 n=key<n.key?n.left:n.right;}
 return {prefix,key,present:false,path};
}
return {status:"STATIC_EXISTING_TREE_LOOKUP_ONLY",rows:[[11,9,1],[5,9,10],[5,14,10]].map(lookup),
 qualification:"Existing frozen CodeTree source inspected. No forward closure recomputation, certificate execution, orbit computation, actual occurrence, or all-time exclusion."};