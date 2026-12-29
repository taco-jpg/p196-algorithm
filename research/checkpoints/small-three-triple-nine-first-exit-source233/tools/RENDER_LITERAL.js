function render(node){
 if(node.k==="atom")return node.v;
 if(node.k==="bound")return "_bound"+node.id;
 if(node.k==="not")return "(¬ "+render(node.body)+")";
 if(node.k==="app")return "("+render(node.f)+" "+render(node.arg)+")";
 if(node.k==="op")return "("+render(node.left)+" "+node.op+" "+render(node.right)+")";
 if(node.k==="quant")return "("+node.q+" "+node.ids.map(id=>"_bound"+id).join(" ")+", "+render(node.body)+")";
 throw Error("Unknown normalized AST kind "+node.k);
}