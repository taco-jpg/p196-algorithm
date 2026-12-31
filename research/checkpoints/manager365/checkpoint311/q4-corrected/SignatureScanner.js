"use strict";
function scan(source) {
  const ns = (source.match(/^namespace ([A-Za-z0-9_.']+)\s*$/m) || [])[1];
  if (!ns) throw new Error("No unique module namespace");
  const opens = [...source.matchAll(/^open [^\n]+/gm)].map(m=>m[0]);
  const starts = [...source.matchAll(/^(private\s+)?(def|theorem)\s+([A-Za-z0-9_']+)/gm)];
  const result = [];
  for (let z=0;z<starts.length;z++) {
    const m=starts[z], end0=z+1<starts.length?starts[z+1].index:source.length;
    let end=end0;
    const tail=source.slice(m.index,end0), stop=tail.search(/^(?:#print axioms|end [A-Za-z0-9_.']+)\b/m);
    if(stop>=0)end=m.index+stop;
    const declaration=source.slice(m.index,end).trimEnd();
    let depth=0, separator=-1;
    for(let i=m[0].length;i<declaration.length-1;i++) {
      const c=declaration[i];
      if(c==="("||c==="["||c==="{")depth++;
      if(c===")"||c==="]"||c==="}")depth--;
      if(depth<0)throw new Error("Unbalanced header: "+m[3]);
      if(depth===0&&declaration.slice(i,i+2)===":="){separator=i;break;}
    }
    if(separator<0)throw new Error("Missing declaration assignment: "+m[3]);
    const header=declaration.slice(0,separator).trimEnd();
    if(/\blet\b/.test(header))throw new Error("Result-type let requires explicit delimiter support: "+m[3]);
    const body=declaration.slice(separator+2).trim();
    let cursor=m[0].length, bindStart=cursor, bindEnd=cursor;
    const args=[];
    while(cursor<header.length) {
      while(/\s/.test(header[cursor]||""))cursor++;
      const c=header[cursor];
      if(c!=="("&&c!=="{"&&c!=="[")break;
      const start=cursor, close=c==="("?")":c==="{"?"}":"]";
      let d=1; cursor++;
      while(cursor<header.length&&d>0){
        if(header[cursor]===c)d++;
        if(header[cursor]===close)d--;
        cursor++;
      }
      if(d)throw new Error("Unbalanced binder: "+m[3]);
      const inside=header.slice(start+1,cursor-1), colon=inside.indexOf(":");
      if(colon<0)throw new Error("Unnamed or untyped public binder: "+m[3]);
      const names=inside.slice(0,colon).trim().split(/\s+/);
      if(names.some(n=>!/^[A-Za-z_][A-Za-z0-9_']*$/.test(n)))
        throw new Error("Unsupported binder spelling: "+m[3]);
      args.push(...names);bindEnd=cursor;
    }
    while(/\s/.test(header[cursor]||""))cursor++;
    if(header[cursor]!==":")throw new Error("Missing result-type colon: "+m[3]);
    const type=header.slice(cursor+1).trim();
    result.push({name:m[3],qualified:ns+"."+m[3],namespace:ns,private:!!m[1],
      kind:m[2],header,binders:header.slice(bindStart,bindEnd).trim(),args,arity:args.length,
      type,body,declaration,opens,offset:m.index,end});
  }
  return result;
}
return {scan};
