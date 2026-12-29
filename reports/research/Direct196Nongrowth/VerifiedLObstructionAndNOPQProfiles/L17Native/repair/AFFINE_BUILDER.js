function apply(x,source){
 let out=source;
 if(out.split(x.insert_before).length!==2)throw Error("Insertion anchor");
 out=out.replace(x.insert_before,x.insert+x.insert_before);
 for(const [old,nu] of x.edits){if(out.split(old).length!==2)throw Error("Edit anchor");out=out.replace(old,nu);}
 let inverse=out;
 for(const [old,nu] of [...x.edits].reverse())inverse=inverse.replace(nu,old);
 inverse=inverse.replace(x.insert,"");
 if(inverse!==source)throw Error("Inverse mismatch");
 return out;
}
return apply;
