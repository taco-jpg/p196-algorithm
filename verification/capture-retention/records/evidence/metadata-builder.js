return (function(before,ops,H){
 let value=JSON.parse(before),raw=before;const stages=[];
 for(const [keys,newValue] of ops){
  let parent=value;for(const key of keys.slice(0,-1))parent=parent[key];
  const oldRaw=raw;parent[keys[keys.length-1]]=JSON.parse(JSON.stringify(newValue));
  raw=JSON.stringify(value,null,2)+"\n";
  let a=0;while(a<oldRaw.length&&a<raw.length&&oldRaw[a]===raw[a])a++;
  let b=oldRaw.length,c=raw.length;while(b>a&&c>a&&oldRaw[b-1]===raw[c-1]){b--;c--;}
  if(a===oldRaw.length&&a===raw.length)continue;
  stages.push({label:"/"+keys.join("/"),offset_utf16:a,offset_utf8:H.utf8(oldRaw.slice(0,a)).length,before:oldRaw.slice(a,b),after:raw.slice(a,c),before_identity:H.pin(oldRaw),after_identity:H.pin(raw)});
 }
 return{raw,identity:H.pin(raw),value,stages,before:H.pin(before)};
});
