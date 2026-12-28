(function parseLean(text,pinText){
  const chars=[...text]; 
  let mask="",i=0,depth=0,inString=false;
  while(i<text.length){
    if(depth){if(text.startsWith("/-",i)){mask+="  ";depth++;i+=2;}
      else if(text.startsWith("-/",i)){mask+="  ";depth--;i+=2;}
      else{mask+=text[i]==="\n"?"\n":" ";i++;}continue;}
    if(inString){mask+=text[i];if(text[i]==="\\"&&i+1<text.length){mask+=text[i+1];i+=2;continue;}
      if(text[i]==='"')inString=false;i++;continue;}
    if(text.startsWith("/-",i)){mask+="  ";depth=1;i+=2;continue;}
    if(text.startsWith("--",i)){while(i<text.length&&text[i]!=="\n"){mask+=" ";i++;}continue;}
    if(text[i]==='"')inString=true;mask+=text[i];i++;
  }
  if(depth||inString)throw Error("unterminated Lean token");
  const all=[...mask.matchAll(/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|inductive|macro|namespace|end|open|set_option|#print|#check|import)\b[^\n]*/gm)];
  const declarations=[];
  for(let z=0;z<all.length;z++){
    const m=all[z],kind=m[2];if(!["def","abbrev","theorem","lemma","structure","inductive","macro"].includes(kind))continue;
    const start=m.index,next=z+1<all.length?all[z+1].index:text.length;
    const masked=mask.slice(start,next),last=masked.search(/\s*$/),end=start+last;
    const body=text.slice(start,end),mb=mask.slice(start,end);
    const nm=kind==="macro"?mb.match(/^macro\s+"([^"]+)"/):mb.match(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive)\s+([^\s(:]+)/);
    if(!nm)throw Error("name: "+mb.slice(0,80));
    let delim,headerEnd;
    if(kind==="macro"){delim=mb.indexOf("=>");headerEnd=start+delim+2;}
    else if(kind==="structure"||kind==="inductive"){const mm=mb.match(/\bwhere\b/);delim=mm?.index??mb.indexOf("\n");headerEnd=start+delim+(mm?5:0);}
    else{
      const x=mb.match(/:=\s*(?:by\b|\n)/);delim=x?.index??mb.indexOf(":=");
      if(delim<0){const alt=mb.match(/\n\s*\|/);if(!alt)throw Error("body marker: "+nm[1]);headerEnd=start+alt.index;}
      else headerEnd=start+delim+2;
    }
    if(headerEnd<=start||headerEnd>end)throw Error("header containment: "+nm[1]);
    const header=text.slice(start,headerEnd);
    declarations.push({name:nm[1],kind,private:m[1]==="private",start_utf16:start,end_utf16:end,header_start_utf16:start,header_end_utf16:headerEnd,text:body,header,complete_body_computed_pin:pinText(body),complete_header_computed_pin:pinText(header)});
  }
  return{declarations,imports:[...mask.matchAll(/^import\s+([^\s]+)/gm)].map(x=>x[1]),options:[...mask.matchAll(/^set_option[^\n]*/gm)].map(x=>x[0]),mask};
})
