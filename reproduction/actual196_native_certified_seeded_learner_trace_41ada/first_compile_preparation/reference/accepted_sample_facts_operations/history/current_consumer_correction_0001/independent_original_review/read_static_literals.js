function parsePythonJSONLiteral(text) {
  let out="", quote=false, escape=false;
  for (let i=0;i<text.length;) {
    const c=text[i];
    if (quote) { out+=c; i++; if(escape) escape=false; else if(c==="\\") escape=true; else if(c==='"') quote=false; continue; }
    if(c==='"'){ quote=true; out+=c; i++; continue; }
    if(c==="'") throw new Error("Only JSON-quoted static literals are admitted");
    let found=false;
    for(const [a,b] of [["True","true"],["False","false"],["None","null"]]){
      if(text.startsWith(a,i) && !/[A-Za-z0-9_]/.test(text[i-1]||"") && !/[A-Za-z0-9_]/.test(text[i+a.length]||"")){
        out+=b;i+=a.length;found=true;break;
      }
    }
    if(!found){out+=c;i++;}
  }
  if(quote||escape)throw new Error("Unterminated literal string");
  return JSON.parse(out);
}
function constantLiteral(source,name){
  const rows=source.split("\n").filter(x=>x.startsWith(name+" = "));
  if(rows.length!==1)throw new Error("Nonunique literal "+name);
  return parsePythonJSONLiteral(rows[0].slice(name.length+3));
}
function equalData(a,b){
  if(a===b)return true;
  if(a===null||b===null||typeof a!==typeof b)return false;
  if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equalData(x,b[i]));
  if(typeof a==="object"){const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equalData(ak,bk)&&ak.every(k=>equalData(a[k],b[k]));}
  return false;
}
return {parsePythonJSONLiteral,constantLiteral,equalData};
