(()=>{
const checks=[];
function check(label,pass,detail){if(!pass)throw Error(label);checks.push({check:label,result:"PASS",detail});}
function mask(s){
 let out=s.split(""),depth=0,quoted=false;
 for(let i=0;i<s.length;i++){
  if(depth){if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";depth++;i++;}else if(s.slice(i,i+2)==="-/"){out[i]=out[i+1]=" ";depth--;i++;}else if(s[i]!=="\n")out[i]=" ";continue;}
  if(quoted){if(s[i]==="\\"){out[i]=" ";if(i+1<s.length)out[++i]=" ";}else{if(s[i]!=="\n")out[i]=" ";if(s[i]==='"')quoted=false;}continue;}
  if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";depth=1;i++;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")out[i++]=" ";i--;}else if(s[i]==='"'){out[i]=" ";quoted=true;}
 }
 if(depth||quoted)throw Error("unterminated lexical item");
 return out.join("");
}
function declarations(s){
 const plain=mask(s),starts=[...plain.matchAll(/^(?:(private|protected)\s+)?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)];
 const barriers=[...plain.matchAll(/^(?:(?:private|protected)\s+)?(?:theorem|lemma|def|abbrev|structure|inductive|instance|macro|namespace|end|open|set_option|section|#print)\b/gm)].map(x=>x.index);
 const docs=[...s.matchAll(/^\/-(?:-|\!)/gm)].map(x=>x.index);
 return starts.map(m=>{
  const boundary=Math.min(s.length,...barriers.filter(i=>i>m.index),...docs.filter(i=>i>m.index));
  const definition=s.slice(m.index,boundary).trimEnd(),end=m.index+definition.length,ms=plain.slice(m.index,end);
  let depth=0,marker=-1;
  for(let i=0;i<ms.length;i++){if("([{".includes(ms[i]))depth++;else if(")]}".includes(ms[i]))depth--;if(depth===0&&(ms.slice(i,i+2)===":="||(["structure","inductive"].includes(m[2])&&/^where\b/.test(ms.slice(i))))){marker=i;break;}}
  if(marker<0)marker=ms.indexOf("\n  |");
  if(marker<0)throw Error("missing declaration body "+m[3]);
  const header=definition.slice(0,marker).trimEnd();
  return {name:m[3],kind:m[2],private:m[1]==="private",start_utf16:m.index,type_end_utf16:m.index+header.length,end_utf16:end,header,definition,header_pin:G.textPin(header),definition_pin:G.textPin(definition)};
 });
}
return {checks,check,mask,declarations};
})()