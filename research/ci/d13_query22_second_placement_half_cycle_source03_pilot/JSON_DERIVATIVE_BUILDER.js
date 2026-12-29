function exactJsonDerivative(oldValue,newValue,baseline,current){
 const ops=[],clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function diff(a,b,path){
  if(same(a,b))return;
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){
   const ka=Object.keys(a),kb=Object.keys(b);
   if(same(ka,kb)){for(const k of ka)diff(a[k],b[k],[...path,Array.isArray(a)?Number(k):k]);return;}
  }
  ops.push({op:"replace",path,old:clone(a),new:clone(b)});
 }
 diff(oldValue,newValue,[]);
 function apply(value,inverse){let out=clone(value);const list=inverse?[...ops].reverse():ops;
  for(const op of list){const before=inverse?op.new:op.old,after=inverse?op.old:op.new;
   if(!op.path.length){if(!same(out,before))throw Error("Whole JSON operand mismatch");out=clone(after);continue;}
   let q=out;for(const k of op.path.slice(0,-1))q=q[k];const k=op.path.at(-1);if(!same(q[k],before))throw Error("JSON operand mismatch "+JSON.stringify(op.path));q[k]=clone(after);
  }return out;
 }
 if(!same(apply(oldValue,false),newValue)||!same(apply(newValue,true),oldValue))throw Error("JSON inverse mismatch");
 return{schema:"p196.exact-json-metadata-derivative.v1",baseline,current,operations:ops,operation_count:ops.length,serialization:"JSON.stringify(value,null,2)+LF; original key order retained",whole_forward_exact:true,whole_inverse_exact:true,consumer_execution:false};
}