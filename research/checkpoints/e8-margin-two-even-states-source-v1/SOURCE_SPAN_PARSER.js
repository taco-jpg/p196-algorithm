(function(){
const G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
function mask(text){
 const a=text.split("");let comment=0,str=false;
 for(let i=0;i<text.length;i++){
  if(comment){if(text.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";comment++;i++;}else if(text.slice(i,i+2)==="-/"){a[i]=a[i+1]=" ";comment--;i++;}else if(text[i]!=="\n")a[i]=" ";continue;}
  if(str){if(text[i]==="\\"){a[i]=" ";if(i+1<text.length){a[i+1]=" ";i++;}}else{if(text[i]!=="\n")a[i]=" ";if(text[i]==='"')str=false;}continue;}
  if(text.slice(i,i+2)==="/-"){a[i]=a[i+1]=" ";comment=1;i++;continue;}
  if(text.slice(i,i+2)==="--"){while(i<text.length&&text[i]!=="\n"){a[i]=" ";i++;}i--;continue;}
  if(text[i]==='"'){a[i]=" ";str=true;}
 }
 if(comment||str)throw Error("Unclosed lexical item");
 return a.join("");
}
function declarations(text){
 const m=mask(text);
 const starts=[...m.matchAll(/^(?:(private|protected) )?(theorem|lemma|def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)/gm)];
 const breaks=[...m.matchAll(/^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|instance|macro|namespace|end|open|set_option|section|#print)\b/gm)].map(x=>x.index);
 const docs=[...text.matchAll(/^\/-(?:-|\!)/gm)].map(x=>x.index);
 return starts.map(s=>{
  let end=Math.min(text.length,...breaks.filter(x=>x>s.index),...docs.filter(x=>x>s.index));
  const raw=text.slice(s.index,end),def=raw.trimEnd();end=s.index+def.length;
  const sm=m.slice(s.index,end);let level=0,marker=-1;
  for(let i=0;i<sm.length;i++){
   const c=sm[i];if(c==="("||c==="["||c==="{")level++;
   else if(c===")"||c==="]"||c==="}")level--;
   if(level===0&&(sm.slice(i,i+2)===":="||((s[2]==="structure"||s[2]==="inductive")&&/^where\b/.test(sm.slice(i))))){marker=i;break;}
  }
  if(marker<0)marker=sm.indexOf("\n  |");
  if(marker<0)throw Error("No body marker "+s[3]);
  const header=def.slice(0,marker).trimEnd();
  return{name:s[3],kind:s[2],private:s[1]==="private",start_utf16:s.index,type_end_utf16:s.index+header.length,end_utf16:end,header,definition:def,header_pin:G.textPin(header),definition_pin:G.textPin(def)};
 });
}
return{mask,declarations};
})()
