
function maskLean(s) {
  let out=s.split(""), depth=0, line=false, quoted=false;
  const blank=i=>{if(s[i]!=="\n"&&s[i]!=="\r")out[i]=" ";};
  for(let i=0;i<s.length;i++){
    if(line){blank(i);if(s[i]==="\n")line=false;continue;}
    if(depth){if(s.slice(i,i+2)==="/-"){blank(i);blank(++i);depth++;}else if(s.slice(i,i+2)==="-/"){blank(i);blank(++i);depth--;}else blank(i);continue;}
    if(quoted){blank(i);if(s[i]==="\\"){if(i+1<s.length)blank(++i);}else if(s[i]==='"')quoted=false;continue;}
    if(s.slice(i,i+2)==="--"){blank(i);blank(++i);line=true;}
    else if(s.slice(i,i+2)==="/-"){blank(i);blank(++i);depth=1;}
    else if(s[i]==='"'){blank(i);quoted=true;}
  }
  if(depth||quoted)throw Error("unterminated lexical form");
  return out.join("");
}
function declarations(s, onlyNames=null) {
  const m=maskLean(s), marks=[...m.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|opaque|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)|^#print\b|^end\b|^namespace\b|^open\b|^set_option\b/gm)];
  return marks.flatMap((b,i)=>{
    if(!b[1]||(onlyNames&&!onlyNames.includes(b[1])))return [];
    const endBound=i+1<marks.length?marks[i+1].index:s.length, nonwhite=m.slice(b.index,endBound).match(/\S(?=\s*$)/);
    const end=b.index+(nonwhite?nonwhite.index+1:0), full=s.slice(b.index,end);
    const pos=m.indexOf(":=",b.index);
    if(pos<0||pos>=end)throw Error("missing defining assignment: "+b[1]);
    const header=s.slice(b.index,pos).trimEnd();
    const prefix=header.match(/^(?:(private|protected|noncomputable)\s+)*(def|abbrev|theorem|lemma|opaque|structure|inductive|class)\s+([A-Za-z_][A-Za-z0-9_'.]*)/);
    return [{name:b[1],kind:prefix[2],visibility:/^private\b/.test(header)?"private":"public",start:b.index,end,header,type:header.slice(prefix[0].length).trim(),full}];
  });
}
return {maskLean,declarations};
