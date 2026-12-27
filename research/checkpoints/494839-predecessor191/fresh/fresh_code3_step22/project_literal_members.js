function projectLiteralTree(declaration){
 const body=declaration.body;
 const tokens=body.match(/\(|\)|\.node|\.empty|\[(?:[0-9,\s]*)\]/g)||[];
 if(tokens.join("").replace(/\s/g,"")!==body.replace(/\s/g,""))throw Error("nonliteral tree syntax "+declaration.qualified_name);
 let p=0,nodes=0,empty=0,maxDepth=0;
 function tree(depth){
  maxDepth=Math.max(maxDepth,depth);
  const t=tokens[p++];
  if(t==="("){const r=tree(depth+1);if(tokens[p++]!==")")throw Error("unbalanced tree");return r;}
  if(t===".empty"){empty++;return [];}
  if(t!==".node")throw Error("tree constructor expected");
  const left=tree(depth+1),lit=tokens[p++];if(!lit?.startsWith("["))throw Error("row literal expected");
  const row=JSON.parse(lit);if(!row.every(x=>Number.isInteger(x)&&x>=0&&x<=18))throw Error("row literal bound");
  const right=tree(depth+1);nodes++;
  return [...left,row,...right];
 }
 const rows=tree(0);
 if(p!==tokens.length||empty!==nodes+1||rows.length!==nodes)throw Error("incomplete literal parse");
 return{rows,syntax:{node_tokens:nodes,empty_tokens:empty,maximum_syntax_depth:maxDepth},declaration:{qualified_name:declaration.qualified_name,source:declaration.source,source_file:declaration.source_file,start_byte:declaration.start_byte,end_byte:declaration.end_byte,full_pin:declaration.full_pin}};
}
