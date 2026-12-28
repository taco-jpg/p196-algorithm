function preparationMetadataUtilities(H,G){
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function functions(text){
  const mm=[...text.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];
  return mm.map((m,i)=>{
   const start=m.index,end=i+1<mm.length?mm[i+1].index:text.length,whole=text.slice(start,end);
   let quote=null,escaped=false,depth=0,headerEnd=-1;
   for(let j=start;j<end;j++){
    const ch=text[j];if(quote){if(escaped)escaped=false;else if(ch==="\\")escaped=true;else if(ch===quote)quote=null;continue;}
    if(ch==='"'||ch==="'"){quote=ch;continue;}if(ch==="(")depth++;else if(ch===")")depth--;else if(ch===":"&&depth===0){headerEnd=j+1;break;}
   }
   if(headerEnd<start||headerEnd>end)throw Error("Function signature containment "+m[1]);
   const header=text.slice(start,headerEnd);
   return {name:m[1],start_utf16:start,end_utf16:end,header_start_utf16:start,header_end_utf16:headerEnd,header,text:whole,pin:G.textPin(whole),header_pin:G.textPin(header)};
  });
 }
 function jsonInverse(label,oldText,newText){
  const a=JSON.parse(oldText),b=JSON.parse(newText),groups=[];
  if(JSON.stringify(a,null,2)+"\n"!==oldText||JSON.stringify(b,null,2)+"\n"!==newText)throw Error("Canonical JSON layout "+label);
  for(const key of new Set([...Object.keys(a),...Object.keys(b)])){
   const old_present=Object.hasOwn(a,key),new_present=Object.hasOwn(b,key);
   if(old_present!==new_present||!eq(a[key],b[key]))groups.push({key,old_present,new_present,...(old_present?{old_value:a[key]}:{}),...(new_present?{new_value:b[key]}:{})});
  }
  return {label,old_pin:G.textPin(oldText),new_pin:G.textPin(newText),old_key_order:Object.keys(a),new_key_order:Object.keys(b),groups};
 }
 function applyText(text,groups,reverse){
  for(const g of reverse?[...groups].reverse():groups){
   const a=reverse?g.new_text:g.old_text,b=reverse?g.old_text:g.new_text,offsets=reverse?g.new_offsets_utf16:g.old_offsets_utf16;
   if(offsets.length!==g.count)throw Error("Inverse group count");
   for(const off of [...offsets].reverse()){if(text.slice(off,off+a.length)!==a)throw Error("Inverse literal "+g.label);text=text.slice(0,off)+b+text.slice(off+a.length);}
  }return text;
 }
 return {eq,functions,jsonInverse,applyText};
}
