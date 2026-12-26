function sourceInventory(text,module,H){
 const re=/^(?:(private|protected)\s+)?(theorem|def|abbrev|structure)\s+([A-Za-z0-9_'.]+)/gm;
 const ms=[...text.matchAll(re)],rows=[];
 for(let i=0;i<ms.length;i++){
  const m=ms[i];let end=i+1<ms.length?ms[i+1].index:text.length;
  for(const mark of ["\n#print axioms","\nend "]){const p=text.indexOf(mark,m.index);if(p>=0&&p<end)end=p;}
  let full=text.slice(m.index,end).trimEnd();
  for(;;){const j=full.lastIndexOf("/--");if(j<0||!/^\/--[\s\S]*?-\/\s*$/.test(full.slice(j)))break;full=full.slice(0,j).trimEnd();}
  full+="\n";
  let split=m[2]==="structure"?-1:full.indexOf(" := by");
  if(split<0&&m[2]!=="structure")split=full.indexOf(" :=");
  if(split>=0)split+=1;
  const type=split<0?full:full.slice(0,split),body=split<0?"":full.slice(split);
  rows.push({module,name:m[3],kind:m[2],visibility:m[1]||"public",complete:H.pin(full),type:H.pin(type),body:H.pin(body),full_type:type,full_body:body});
 }
 return rows;
}
