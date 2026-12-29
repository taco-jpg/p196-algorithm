function renderStrictType(ast) {
 const atom=s=>/^\$\d+_\d+$/.test(s)?"_bound"+s.slice(1):s;
 if(ast.atom!==undefined)return atom(ast.atom);
 if(ast.op==="∀"||ast.op==="∃")return "("+ast.op+" "+ast.bind.map(atom).join(" ")+", "+renderStrictType(ast.body)+")";
 if(ast.op==="app")return "("+renderStrictType(ast.head)+" "+ast.args.map(renderStrictType).join(" ")+")";
 if(ast.arg)return "("+ast.op+" "+renderStrictType(ast.arg)+")";
 return "("+renderStrictType(ast.left)+" "+ast.op+" "+renderStrictType(ast.right)+")";
}

