  function mask(s) {
    let out="",block=0,line=false,str=false;
    for(let i=0;i<s.length;i++){
      const a=s[i],b=s[i+1];
      if(line){if(a==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(block){if(a==="/"&&b==="-"){block++;out+="  ";i++;}
        else if(a==="-"&&b==="/"){block--;out+="  ";i++;}
        else out+=a==="\n"?"\n":" ";continue;}
      if(str){if(a==="\\"&&b!==undefined){out+="  ";i++;}else if(a==='"'){str=false;out+=" ";}else out+=a==="\n"?"\n":" ";continue;}
      if(a==="-"&&b==="-"){line=true;out+="  ";i++;}
      else if(a==="/"&&b==="-"){block=1;out+="  ";i++;}
      else if(a==='"'){str=true;out+=" ";}
      else out+=a;
    }
    return out;
  }
  function parts(dec) {
    const m=/^(?:(?:private|protected) )?(def|theorem)\s+([A-Za-z0-9_'.]+)\s*/.exec(dec);
    if(!m)throw Error("unsupported declaration");
    const masked=mask(dec);let depth=0,colon=-1,sep=-1;
    for(let i=m[0].length;i<masked.length;i++){
      const c=masked[i];
      if("({[".includes(c))depth++;
      else if(")}]".includes(c))depth--;
      if(c===":"&&depth===0&&masked[i+1]!=="="&&colon<0)colon=i;
      if(c===":"&&masked[i+1]==="="&&depth===0&&colon>=0){
        if(m[1]==="def" || /^\s*by\b/.test(masked.slice(i+2))){sep=i;break;}
      }
    }
    if(colon<0||sep<0)throw Error("missing complete declaration delimiter: "+m[2]);
    const binders=dec.slice(m[0].length,colon).trim();
    const b=mask(binders);const args=[];
    for(let i=0;i<b.length;){
      if(!"({[".includes(b[i])){i++;continue;}
      let start=++i,n=1;
      while(i<b.length&&n){if("({[".includes(b[i]))n++;else if(")}]".includes(b[i]))n--;i++;}
      const inner=b.slice(start,i-1);let d=0,c=-1;
      for(let j=0;j<inner.length;j++){if("({[".includes(inner[j]))d++;else if(")}]".includes(inner[j]))d--;if(inner[j]===":"&&d===0){c=j;break;}}
      if(c<0)throw Error("untyped binder");
      args.push(...inner.slice(0,c).trim().split(/\s+/));
    }
    return {kind:m[1],name:m[2],header:dec.slice(0,sep).trim(),binders,
      type:dec.slice(colon+1,sep).trim(),body:dec.slice(sep+2).trim(),args};
  }

return parts;
