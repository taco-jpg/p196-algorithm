function parseSavedPrefixTrees(dataText,H){
const decs=parseLeanDeclarations(dataText,H),asts=new Map();
const treeDecls=decs.filter(d=>d.kind==="def"&&/^private def forced24_0Piece|^def forced24_0Tree/.test(d.type));
function parseBody(body,label){
 let i=0;const ws=()=>{while(i<body.length&&/\s/.test(body[i]))i++;};
 function term(){
  ws();
  if(body[i]==="("){i++;const x=term();ws();if(body[i++]!==")")throw Error("close paren "+label+" "+i);return x;}
  if(body.startsWith(".empty",i)){i+=6;return {kind:"empty"};}
  if(body.startsWith(".node",i)){i+=5;const left=term();ws();if(body[i]!=="[")throw Error("row start "+label);const j=body.indexOf("]",i);if(j<0)throw Error("row end "+label);const literal=body.slice(i,j+1);if(!/^\[\d+(?:,\d+)*\]$/.test(literal))throw Error("row grammar "+label);const row=JSON.parse(literal);i=j+1;const right=term();return {kind:"node",left,row,right};}
  const m=/^[A-Za-z_][A-Za-z0-9_]*/.exec(body.slice(i));if(!m)throw Error("tree token "+label+" "+i);i+=m[0].length;return {kind:"ref",name:m[0]};
 }
 const ast=term();ws();if(i!==body.length)throw Error("tree trailing "+label+" "+body.slice(i,i+50));return ast;
}
for(const d of treeDecls)asts.set(d.name,parseBody(d.body,d.name));
function deref(x,seen=new Set()){if(x.kind!=="ref")return x;if(seen.has(x.name))throw Error("tree cycle "+x.name);const target=asts.get(x.name);if(!target)throw Error("unknown tree ref "+x.name);const n=new Set(seen);n.add(x.name);return deref(target,n);}
const root=deref(asts.get("forced24_0Tree"));
function count(t){t=deref(t);return t.kind==="empty"?0:1+count(t.left)+count(t.right);}
function at(path){let t=root;for(const bit of path){t=deref(t);if(t.kind!=="node")throw Error("empty structural path "+path);t=bit==="0"?t.left:t.right;}return deref(t);}
function ordered(t,out=[]){t=deref(t);if(t.kind==="node"){ordered(t.left,out);out.push(t.row);ordered(t.right,out);}return out;}
const leafNodes=[],parentNodes=[];
for(let n=0;n<128;n++){const path=n.toString(2).padStart(7,"0"),t=at(path);leafNodes.push({path,count:count(t),rows_pin:H.pin(JSON.stringify(ordered(t)))});}
for(let depth=0;depth<7;depth++)for(let n=0;n<2**depth;n++){const path=depth?n.toString(2).padStart(depth,"0"):"";const t=at(path);parentNodes.push({path,row:t.row,left:path+"0",right:path+"1"});}
return {schema:"p196.prefix_tree.source_structural_snapshot.v1",definitions:treeDecls.map(d=>({name:d.name,full_pin:d.full_pin})),root_count:count(root),root_rows_pin:H.pin(JSON.stringify(ordered(root))),leafNodes,parentNodes,leaf_count_sum:leafNodes.reduce((a,x)=>a+x.count,0),original_text_pin:H.pin(dataText)};
}
