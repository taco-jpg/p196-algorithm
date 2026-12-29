function productReviewKit(n,H){
 const rows=load(n+":checks")||[],get=p=>load(n+":file:"+p),raw=p=>load(n+":file:"+p+"Raw");
 const norm=x=>x&&({bytes:x.bytes,sha256:x.sha256??x.sha,git_blob:x.git_blob??x.blob});
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 function eq(id,actual,expected){const pass=canonical(actual)===canonical(expected);rows.push({id,pass,actual:actual===undefined?"<undefined>":actual,expected:expected===undefined?"<undefined>":expected});return pass;}
 function yes(id,b){return eq(id,!!b,true);}
 function jsonSlice(src,left,right){const p=src.indexOf(left);if(p<0)throw Error("Missing metadata literal "+left);const q=src.indexOf(right,p+left.length);if(q<0)throw Error("Missing literal terminator "+right);return JSON.parse(src.slice(p+left.length,q));}
 function transform(id,before,after,ops,bpin,apin){
   eq(id+"/initial",H.describe(before),norm(bpin));eq(id+"/final",H.describe(after),norm(apin));
   let text=before;
   for(let i=0;i<ops.length;i++){const o=ops[i],p=o.offset_utf16;
     if(o.before_pin)eq(id+"/forward/"+i+"/before_pin",H.describe(text),norm(o.before_pin));
     eq(id+"/forward/"+i+"/declared_slice",text.slice(p,p+o.before.length),o.before);
     if(o.occurrences!==undefined)eq(id+"/forward/"+i+"/literal_count",text.split(o.before).length-1,o.occurrences);
     text=text.slice(0,p)+o.after+text.slice(p+o.before.length);
     if(o.after_pin)eq(id+"/forward/"+i+"/after_pin",H.describe(text),norm(o.after_pin));
   }
   eq(id+"/whole_forward",text,after);
   for(let i=ops.length-1;i>=0;i--){const o=ops[i],p=o.offset_utf16;
     eq(id+"/inverse/"+i+"/declared_slice",text.slice(p,p+o.after.length),o.after);
     text=text.slice(0,p)+o.before+text.slice(p+o.after.length);
     if(o.before_pin)eq(id+"/inverse/"+i+"/before_pin",H.describe(text),norm(o.before_pin));
   }
   eq(id+"/whole_inverse",text,before);
 }
 return {rows,get,raw,norm,eq,yes,jsonSlice,transform,save(){store(n+":checks",rows);return {checks:rows.length,failed:rows.filter(x=>!x.pass)};}};
}
