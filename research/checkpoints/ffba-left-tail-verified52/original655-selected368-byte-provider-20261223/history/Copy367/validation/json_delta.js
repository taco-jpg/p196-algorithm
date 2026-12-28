function completeJsonDelta(beforeText,afterText,H,label) {
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),changes=[];
 function walk(a,b,path) {
  if(JSON.stringify(a)===JSON.stringify(b))return;
  if(a&&b&&!Array.isArray(a)&&!Array.isArray(b)&&typeof a==="object"&&typeof b==="object"){
   for(const k of [...new Set([...Object.keys(a),...Object.keys(b)])].sort()){
    const p=path.concat(k);
    if(!(k in a))changes.push({path:p,operation:"add",after:b[k]});
    else if(!(k in b))changes.push({path:p,operation:"remove",before:a[k]});
    else walk(a[k],b[k],p);
   }
  }else changes.push({path,operation:"replace",before:a,after:b});
 }
 walk(before,after,[]);
 let left=0;while(left<beforeText.length&&left<afterText.length&&beforeText[left]===afterText[left])left++;
 let right=0;while(right<beforeText.length-left&&right<afterText.length-left&&beforeText[beforeText.length-1-right]===afterText[afterText.length-1-right])right++;
 const e={before_offset:left,after_offset:left,before:beforeText.slice(left,beforeText.length-right),after:afterText.slice(left,afterText.length-right)};
 const inverse=afterText.slice(0,left)+e.before+afterText.slice(left+e.after.length);
 if(inverse!==beforeText)throw Error("Exact JSON inverse");
 return{schema:"p196-copy342-"+label+"-complete-delta/v1",before:H.id(beforeText),after:H.id(afterText),field_changes:changes,text_edits:[e],whole_inverse_exact:true,object_key_order_preserved_by_text_inverse:true};
}

