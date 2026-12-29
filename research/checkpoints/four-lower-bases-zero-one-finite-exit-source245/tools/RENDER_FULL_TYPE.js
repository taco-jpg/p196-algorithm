function render(ast){
 if(ast.k==="id"||ast.k==="num")return ast.v;
 if(ast.k==="app")return "("+render(ast.f)+" "+render(ast.x)+")";
 if(ast.k==="op")return "("+render(ast.a)+" "+ast.op+" "+render(ast.b)+")";
 if(ast.k==="∀"||ast.k==="∃")return "("+ast.k+" "+ast.v+", "+render(ast.body)+")";
 throw Error("unknown type node");
}