function applyText(s,groups,reverse=false){
 for(const g of reverse?[...groups].reverse():groups){
  const a=reverse?g.new_text:g.old_text,b=reverse?g.old_text:g.new_text;
  const positions=reverse?g.new_offsets_utf16:g.old_offsets_utf16;
  if(positions.length!==g.count)throw Error("inverse region count "+g.label);
  for(const p of [...positions].reverse()){
    if(s.slice(p,p+a.length)!==a)throw Error("inverse exact region "+g.label+" at "+p);
    s=s.slice(0,p)+b+s.slice(p+a.length);
  }
 }return s;
}
