return function imports(src){
 let out="",i=0,n=src.length,depth=0;
 while(i<n){
  const tokens=depth?["/-","-/"]:["/-","--",'"'];
  let j=n,token=null;
  for(const t of tokens){const p=src.indexOf(t,i);if(p>=0&&(p<j||(p===j&&t<token))){j=p;token=t;}}
  out+=depth?(src.slice(i,j).match(/\n/g)||[]).map(()=>"\n").join(""):src.slice(i,j);
  if(token===null)break;
  i=j+token.length;
  if(token==="/-")depth++;
  else if(depth)depth--;
  else if(token==='"'){const m=src.slice(j).match(/^"(?:\\.|[^"\\])*"/s);out+='""';i=m?j+m[0].length:n;}
  else{j=src.indexOf("\n",i);i=j<0?n:j;}
 }
 return [...out.matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
};