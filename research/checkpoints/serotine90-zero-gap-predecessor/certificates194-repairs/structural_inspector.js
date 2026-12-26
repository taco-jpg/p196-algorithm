"use strict";
function inspectSavedCertificate(source) {
 const defs=new Map();
 for(const m of source.matchAll(/^(?:private )?def (\w+) : StateTree :=\s*([\s\S]*?)\n\n/gm)){
  const tokens=m[2].match(/StateTree\.(?:node|empty)|[A-Za-z_][A-Za-z_0-9]*|\d+|[()⟨⟩,]/g)||[];let p=0;
  function parse(){
   const t=tokens[p++];
   if(t==="("){const a=parse();if(tokens[p++]!==")")throw Error("close");return a;}
   if(t==="StateTree.empty")return {kind:"empty"};
   if(t==="StateTree.node"){
    if(tokens[p++]!=="⟨")throw Error("tuple");const values=[];
    while(tokens[p]!=="⟩"){const v=tokens[p++];if(v!==",")values.push(Number(v));}p++;
    return {kind:"node",values,left:parse(),right:parse()};
   }
   if(/^[A-Za-z_]\w*$/.test(t))return {kind:"ref",name:t};
   throw Error("token "+t);
  }
  const tree=parse();if(p!==tokens.length)throw Error("trailing "+m[1]);defs.set(m[1],tree);
 }
 const count=(t,seen=[])=>t.kind==="empty"?0:t.kind==="ref"?count(defs.get(t.name),[...seen,t.name]):1+count(t.left,seen)+count(t.right,seen);
 const leafRe=/private theorem (\w+) :\n    allStates \(cellCheck ([\w.]+) (\d+) (\w+)\) (\w+) = true := by decide\n/g;
 const internalRe=/private theorem (\w+) :\n    allStates \(cellCheck ([\w.]+) (\d+) (\w+)\) (\w+) = true := by\n  exact allStates_node_intro _ _ _ _ \(by decide\)\n    (\w+) (\w+)\n/g;
 const leaves=[...source.matchAll(leafRe)].map(m=>({name:m[1],target:m[2],output:+m[3],filter:m[4],component:m[5],nodes:count(defs.get(m[5])),offset:m.index,text:m[0]}));
 const internals=[...source.matchAll(internalRe)].map(m=>({name:m[1],target:m[2],output:+m[3],filter:m[4],component:m[5],left:m[6],right:m[7],offset:m.index,text:m[0]}));
 return {defs:[...defs],leaves,internals,publicTreeSizes:[...source.matchAll(/^def (\w+) : StateTree := (\w+)\n/gm)].map(m=>({name:m[1],nodes:count(defs.get(m[2]))}))};
}
