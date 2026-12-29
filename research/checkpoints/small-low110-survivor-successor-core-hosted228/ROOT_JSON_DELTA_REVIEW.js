function reviewJsonDeltas228(files,delta){
 const rows=[],clone=x=>JSON.parse(JSON.stringify(x));
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x);
 const equal=(a,b)=>canon(a)===canon(b),at=(r,p)=>p.reduce((a,k)=>a[k],r);
 function put(root,path,value,remove=false){if(!path.length)return value;const obj=at(root,path.slice(0,-1)),key=path.at(-1);if(remove)delete obj[key];else obj[key]=value;return root;}
 for(const group of delta.metadata){
  for(const reverse of [false,true]){
   let root=JSON.parse(files[reverse?group.after_path:group.before_path]);
   for(const [index,op] of (reverse?[...group.operations].reverse():group.operations).entries()){
    const path=op.path,holder=path.length?at(root,path.slice(0,-1)):null,key=path.at(-1);
    const exists=path.length?Object.prototype.hasOwnProperty.call(holder,key):true;
    const old=exists?at(root,path):undefined;
    let ok=false;
    if(op.kind==="replace"){
     ok=exists&&equal(old,reverse?op.after:op.before);
     if(ok)root=put(root,path,clone(reverse?op.before:op.after));
    }else if(op.kind==="append"){
     ok=Array.isArray(old)&&old.length===(reverse?op.after_length:op.before_length);
     if(reverse)ok=ok&&equal(old.slice(op.before_length),op.after);
     if(ok)root=put(root,path,reverse?old.slice(0,op.before_length):old.concat(clone(op.after)));
    }else if(op.kind==="add"||op.kind==="remove"){
     const adding=(op.kind==="add")!==reverse,value=op.kind==="add"?op.after:op.before;
     ok=adding?!exists:exists&&equal(old,value);
     if(ok)root=put(root,path,adding?clone(value):null,!adding);
    }else throw Error("Unknown JSON delta kind");
    rows.push({name:group.label+"."+(reverse?"inverse":"forward")+".operation."+index,kind:op.kind,path,pass:ok});
    if(!ok)return {rows,failure:rows.at(-1)};
   }
   for(const order of [...group.key_orders].sort((a,b)=>b.path.length-a.path.length)){
    const object=at(root,order.path),keys=reverse?order.before:order.after;
    const ok=equal(Object.keys(object).sort(),[...keys].sort());
    rows.push({name:group.label+"."+(reverse?"inverse":"forward")+".key_order."+JSON.stringify(order.path),pass:ok});
    if(!ok)return {rows,failure:rows.at(-1)};
    root=put(root,order.path,Object.fromEntries(keys.map(k=>[k,object[k]])));
   }
   rows.push({name:group.label+"."+(reverse?"inverse":"forward")+".whole_body",pass:JSON.stringify(root,null,2)+"\n"===files[reverse?group.before_path:group.after_path]});
  }
 }
 return {rows,failure:rows.find(r=>!r.pass)||null};
}