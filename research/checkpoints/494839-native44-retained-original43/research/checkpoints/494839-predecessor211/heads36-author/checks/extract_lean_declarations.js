function extractLeanDeclarations(text,path,pin,H) {
  const chars=text.split(""),mask=chars.slice();let block=0,line=false,string=false,escaped=false;
  for(let i=0;i<chars.length;i++){
    const c=chars[i],n=chars[i+1];
    if(line){if(c==="\n")line=false;else mask[i]=" ";continue;}
    if(block){mask[i]=c==="\n"?"\n":" ";if(c==="/"&&n==="-"){mask[++i]=" ";block++;}else if(c==="-"&&n==="/"){mask[++i]=" ";block--;}continue;}
    if(string){mask[i]=c==="\n"?"\n":" ";if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')string=false;continue;}
    if(c==="-"&&n==="-"){mask[i]=mask[++i]=" ";line=true;continue;}
    if(c==="/"&&n==="-"){mask[i]=mask[++i]=" ";block=1;continue;}
    if(c==='"'){mask[i]=" ";string=true;}
  }
  const masked=mask.join("");
  const commands=[...masked.matchAll(/^(?:(?:private|protected|noncomputable)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive|namespace|end|open|set_option|#print)\b[^\n]*/gm)];
  let ns=[];const out=[];
  for(let j=0;j<commands.length;j++){
    const m=commands[j],line=m[0];
    if(/^namespace /.test(line)){ns.push(line.slice(10).trim());continue;}
    if(/^end(?: |$)/.test(line)){ns.pop();continue;}
    const dm=/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|structure|inductive)\s+([^\s(:]+)/.exec(line);
    if(!dm)continue;
    const start=m.index,limit=j+1<commands.length?commands[j+1].index:text.length;
    let end=limit;while(end>start&&/\s/.test(masked[end-1]))end--;
    const full=text.slice(start,end),mf=masked.slice(start,end);let split=-1,separator="",bodyStart=-1;
    if(dm[2]==="structure"||dm[2]==="inductive"){
      const w=/\bwhere\b/.exec(mf);if(!w)throw Error("missing where "+dm[3]);split=w.index;bodyStart=split+w[0].length;separator=text.slice(start+split,start+bodyStart);
    }else{
      let round=0,square=0,curly=0;
      for(let i=0;i<mf.length-1;i++){
        const c=mf[i];if(c==="(")round++;else if(c===")")round--;else if(c==="[")square++;else if(c==="]")square--;else if(c==="{")curly++;else if(c==="}")curly--;
        if(c===":"&&mf[i+1]==="="&&round===0&&square===0&&curly===0){split=i;bodyStart=i+2;separator=":=";break;}
      }
      const whereHeader=/\bwhere\b/.exec(mf);
      if(whereHeader&&(split<0||whereHeader.index<split)){split=whereHeader.index;bodyStart=split+5;separator="where";}
      if(split<0){const q=/\n[ \t]*\|/.exec(mf);if(!q)throw Error("missing body "+dm[3]);split=q.index;bodyStart=split+1;separator="\n";}
    }
    const type=full.slice(0,split),body=full.slice(bodyStart);
    if(type+separator+body!==full)throw Error("reconstruction "+dm[3]);
    out.push({name:dm[3],qualified_name:ns.concat(dm[3]).join("."),kind:dm[2],visibility:dm[1]||"public",source_file:path,source:pin,span:{start_byte:H.utf8(text.slice(0,start)).length,end_byte:H.utf8(text.slice(0,end)).length},full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
  }
  return out;
}
