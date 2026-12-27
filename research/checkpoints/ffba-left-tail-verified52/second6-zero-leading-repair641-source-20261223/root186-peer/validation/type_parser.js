  function mask(s){
    let out="",i=0,depth=0,line=false,str=false;
    while(i<s.length){
      const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";i++;continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i+=2;continue;}if(c==="-"&&n==="/"){depth--;out+="  ";i+=2;continue;}out+=c==="\n"?"\n":" ";i++;continue;}
      if(str){out+=c;if(c==="\\"){if(i+1<s.length){out+=n;i+=2;continue;}}if(c==='"')str=false;i++;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i+=2;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i+=2;continue;}
      if(c==='"')str=true;out+=c;i++;
    }
    if(depth)throw Error("Unclosed block comment");
    return out;
  }
  const norm=s=>s.replace(/\s+/g,"").trim();
  function declarations(s){
    const m=mask(s), rows=[...m.matchAll(/^(private )?(theorem|lemma|def|abbrev) ([A-Za-z0-9_']+)/gm)];
    return rows.map((r,i)=>{
      const start=r.index,limit=i+1<rows.length?rows[i+1].index:m.length;
      let depth=0,cut=-1;
      for(let j=start;j<limit-1;j++){
        if("([{".includes(m[j]))depth++;
        if(")]}".includes(m[j]))depth--;
        if(m[j]===":"&&m[j+1]==="="&&depth===0){cut=j;break;}
      }
      if(cut<0)throw Error("Missing definition delimiter "+r[3]);
      return {name:r[3],kind:r[2],private:!!r[1],start,header:s.slice(start,cut).trim(),header_masked:m.slice(start,cut).trim(),definition:s.slice(cut+2,limit).trim()};
    });
  }
  const strip=s=>{s=s.trim();while(s[0]==="("){let d=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){last=i;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
  const conjunction=s=>{s=strip(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}return null;};
  function typeParts(d){const h=d.header_masked;let dep=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))dep++;if(")]}".includes(h[i]))dep--;if(h[i]===":"&&dep===0)return{binders:h.slice(h.indexOf(d.name)+d.name.length,i).trim(),result:h.slice(i+1).trim()};}throw Error("No result "+d.name);}

return {mask,declarations,typeParts,conjunction,strip,norm};
