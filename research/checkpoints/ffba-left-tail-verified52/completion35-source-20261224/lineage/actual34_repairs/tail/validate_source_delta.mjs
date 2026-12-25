export const scanAllHeaders = function(source){
 let clean="",depth=0,line=false,string=false,escape=false;for(let i=0;i<source.length;i++){const c=source[i],n=source[i+1];if(line){if(c==="\n"){line=false;clean+="\n";}else clean+=" ";continue;}if(depth){if(c==="/"&&n==="-"){depth++;clean+="  ";i++;}else if(c==="-"&&n==="/"){depth--;clean+="  ";i++;}else clean+=c==="\n"?"\n":" ";continue;}if(string){clean+=c==="\n"?"\n":" ";if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')string=false;continue;}if(c==="/"&&n==="-"){depth=1;clean+="  ";i++;}else if(c==="-"&&n==="-"){line=true;clean+="  ";i++;}else if(c==='"'){string=true;clean+=" ";}else clean+=c;}
 const stack=[],headers=[],audits=[];const events=/^(namespace\s+([\w.]+)|end(?:\s+([\w.]+))?\s*$|((?:private\s+)?theorem)\s+([\w.]+)|#print\s+axioms\s+([\w.]+))/gm;let z;while((z=events.exec(clean))){if(z[2])stack.push(z[2]);else if(z[1].startsWith("end")){if(!stack.length)throw Error("Unmatched namespace end");stack.pop();}else if(z[4]){const tail=clean.slice(z.index),end=/:=\s*by\b/.exec(tail);if(!end)throw Error("Missing proof delimiter");headers.push({name:z[5],endpoint:[...stack,z[5]].join("."),statement:source.slice(z.index,z.index+end.index).trim()});}else if(z[6])audits.push([...stack,z[6]].join("."));}if(stack.length)throw Error("Unclosed namespace");return {headers,audits};};
export const applyUnifiedDiff = function applyDiff(original,diff,inverse=false){
const input=original.split("\n");if(input.at(-1)==="")input.pop();const result=[];let pos=0;const lines=diff.split("\n");let i=2;
while(i<lines.length&&lines[i]){const m=/^@@ -(\d+),(\d+) \+(\d+),(\d+) @@$/.exec(lines[i++]);if(!m)throw Error("Malformed hunk");const start=Number(m[inverse?3:1])-1;result.push(...input.slice(pos,start));pos=start;while(i<lines.length&&!lines[i].startsWith("@@")&&lines[i]!==""){let line=lines[i++],tag=line[0],body=line.slice(1);if(inverse)tag=tag==="+"?"-":tag==="-"?"+":tag;if(tag===" "||tag==="-"){if(input[pos]!==body)throw Error("Diff source mismatch");pos++;}if(tag===" "||tag==="+")result.push(body);}}
result.push(...input.slice(pos));return result.join("\n")+"\n";};
export function validateSourcePair(original,current,diff,sites) {
  let forward=original, inverse=current;
  for(const site of sites) { if(forward.split(site.old).length!==2) throw Error("Nonunique old site"); forward=forward.replace(site.old,site.new); }
  for(const site of [...sites].reverse()) { if(inverse.split(site.new).length!==2) throw Error("Nonunique new site"); inverse=inverse.replace(site.new,site.old); }
  if(forward!==current||inverse!==original) throw Error("Byte reconstruction mismatch");
  if(applyUnifiedDiff(original,diff)!==current||applyUnifiedDiff(current,diff,true)!==original) throw Error("Diff mismatch");
  if(JSON.stringify(scanAllHeaders(original))!==JSON.stringify(scanAllHeaders(current))) throw Error("Header or audit mismatch");
  for(const prefix of ["import ","set_option "]) if(JSON.stringify(original.split("\n").filter(x=>x.startsWith(prefix)))!==JSON.stringify(current.split("\n").filter(x=>x.startsWith(prefix)))) throw Error("Preamble mismatch");
  return true;
}
