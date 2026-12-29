function applyExactUnifiedPatch(patch,before) {
 const lines=patch.split("\n"),outputs={};let i=0;
 while(i<lines.length){
  if(i===lines.length-1&&lines[i]==="")break;
  if(!lines[i].startsWith("--- a/"))throw Error("Expected exact old path");
  const path=lines[i++].slice(6);if(lines[i++]!=="+++ b/"+path)throw Error("New path differs");
  const source=before[path];if(typeof source!=="string"||!source.endsWith("\n"))throw Error("Missing complete beforeimage");
  const original=source.slice(0,-1).split("\n"),out=[];let cursor=0;
  while(i<lines.length&&!lines[i].startsWith("--- a/")){
   if(i===lines.length-1&&lines[i]===""){i++;break;}
   const m=lines[i++].match(/^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@/);if(!m)throw Error("Malformed hunk");
   const start=Number(m[1])-1,oldCount=m[2]===undefined?1:Number(m[2]),newCount=m[4]===undefined?1:Number(m[4]);
   if(start<cursor)throw Error("Hunk overlap");out.push(...original.slice(cursor,start));cursor=start;
   let oldN=0,newN=0;
   while(oldN<oldCount||newN<newCount){const line=lines[i++],kind=line[0],text=line.slice(1);
    if(kind===" "||kind==="-"){if(original[cursor++]!==text)throw Error("Exact context mismatch "+path);oldN++;}
    if(kind===" "||kind==="+"){out.push(text);newN++;}
    if(![" ","-","+"].includes(kind))throw Error("Unknown hunk line");
   }
   if(oldN!==oldCount||newN!==newCount)throw Error("Hunk count mismatch");
  }
  out.push(...original.slice(cursor));outputs[path]=out.join("\n")+"\n";
 }
 return outputs;
}
