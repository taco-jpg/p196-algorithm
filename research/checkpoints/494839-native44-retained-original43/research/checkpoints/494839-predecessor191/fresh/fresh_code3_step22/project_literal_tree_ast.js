function parseLiteralTreeAst(declaration) {
  const body=declaration.body;
  const tokens=body.match(/\(|\)|\.node|\.empty|\[(?:[0-9,\s]*)\]/g)||[];
  if(tokens.join("").replace(/\s/g,"")!==body.replace(/\s/g,""))throw Error("nonliteral tree syntax");
  let position=0;
  function parse() {
    const token=tokens[position++];
    if(token==="("){const result=parse();if(tokens[position++]!==")")throw Error("unbalanced tree");return result;}
    if(token===".empty")return null;
    if(token!==".node")throw Error("expected node");
    const left=parse(), literal=tokens[position++];
    if(!literal?.startsWith("["))throw Error("expected literal");
    const row=JSON.parse(literal);
    if(!row.every(x=>Number.isSafeInteger(x)&&0<=x&&x<=18))throw Error("invalid literal");
    return [left,row,parse()];
  }
  const ast=parse();
  if(position!==tokens.length)throw Error("unconsumed tree syntax");
  return ast;
}
