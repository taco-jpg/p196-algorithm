function pythonFunctionText(source,name) {
 const lines=source.split("\n"),start=lines.findIndex(x=>x.startsWith("def "+name+"("));
 if(start<0)throw Error("Missing function "+name);
 let end=start+1;
 while(end<lines.length){if(lines[end].trim()&&!/^[ \t]/.test(lines[end]))break;end++;}
 return lines.slice(start,end).join("\n").trimEnd();
}
function checkLiteralMetadataPaths(functionText,known) {
  const pattern=new RegExp("\\b("+Object.keys(known).join("|")+")\\s*((?:\\[\\s*[\"'][^\"'\\n]+[\"']\\s*\\]\\s*)+)","g");
  const checks=[],seen=new Set();
  for(const match of functionText.matchAll(pattern)){
    const keys=[...match[2].matchAll(/\[\s*(["'])(.*?)\1\s*\]/g)].map(m=>m[2]),signature=match[1]+keys.map(k=>"["+JSON.stringify(k)+"]").join("");
    if(seen.has(signature))continue;seen.add(signature);
    let value=known[match[1]],present=true;
    for(const key of keys){if(value===null||typeof value!=="object"||!Object.prototype.hasOwnProperty.call(value,key)){present=false;break;}value=value[key];}
    checks.push({path:signature,present});
  }
  return checks;
}

