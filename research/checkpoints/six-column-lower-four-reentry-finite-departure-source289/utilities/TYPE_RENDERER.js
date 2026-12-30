function render(ast,stack=[]){
 const k=ast[0];
 if(k==="free"||k==="num")return ast[1];
 if(k==="bound"){const name=stack[stack.length-1-ast[1]];if(name===undefined)throw Error("Escaped bound");return name;}
 if(k==="app")return "("+render(ast[1],stack)+" "+render(ast[2],stack)+")";
 if(k==="op")return "("+render(ast[2],stack)+" "+ast[1]+" "+render(ast[3],stack)+")";
 if(k==="bind"){
  const name="_literal"+counter.next++;
  const binder=ast[2]===null?name:"("+name+" : "+render(ast[2],stack)+")";
  return "("+ast[1]+" "+binder+", "+render(ast[3],[...stack,name])+")";
 }
 throw Error("Unsupported AST "+k);
}