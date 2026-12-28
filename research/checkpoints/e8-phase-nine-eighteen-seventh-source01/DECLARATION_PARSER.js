(function(s,module,G,H){
 function maskComments(t){let out=t.split(""),depth=0,line=false,str=false;
  for(let i=0;i<t.length;i++){const a=t[i],b=t[i+1];
   if(line){if(a==="\n")line=false;else out[i]=" ";continue;}
   if(depth){if(a==="/"&&b==="-"){out[i]=out[i+1]=" ";depth++;i++;continue;}if(a==="-"&&b==="/"){out[i]=out[i+1]=" ";depth--;i++;continue;}if(a!=="\n")out[i]=" ";continue;}
   if(str){if(a==="\\"){i++;continue;}if(a==='"')str=false;continue;}
   if(a==='"'){str=true;continue;}
   if(a==="-"&&b==="-"){out[i]=out[i+1]=" ";line=true;i++;continue;}
   if(a==="/"&&b==="-"){out[i]=out[i+1]=" ";depth=1;i++;}
  }return out.join("");
 }
 const masked=maskComments(s);
 const starts=[...masked.matchAll(/^(private\s+)?(theorem|def|structure|abbrev|macro)\s+(?:"([^"]+)"|([A-Za-z0-9_'.]+))/gm)];
 return starts.map((m,i)=>{
  let end=i+1<starts.length?starts[i+1].index:s.length;
  const stopper=/^(?:#print|end\s)/m.exec(masked.slice(m.index,end));
  if(stopper)end=m.index+stopper.index;
  const segment=s.slice(m.index,end);const doc=segment.lastIndexOf("\n/--");
  if(doc>=0&&/^\n\/--[\s\S]*?-\/\s*$/.test(segment.slice(doc)))end=m.index+doc;
  while(end>m.index&&/\s/.test(s[end-1]))end--;
  const text=s.slice(m.index,end),plain=masked.slice(m.index,end),kind=m[2];let h;
  if(kind==="macro")h=plain.indexOf("=>")+2;else if(kind==="structure"){const w=/\bwhere\b/.exec(plain);h=w?w.index+5:-1;}else {h=plain.indexOf(":=");if(h<0&&kind==="def"){const e=/^[ \t]*\|/m.exec(plain);h=e?e.index:-1;}}
  if(h<0)throw Error("Missing header delimiter "+m[0]);
  while(h>0&&/\s/.test(text[h-1]))h--;
  const header=text.slice(0,h),name=m[3]||m[4];
  const scopes=[];for(const z of masked.slice(0,m.index).matchAll(/^(namespace|section|end)(?:[ \t]+([^\s]+))?[ \t]*$/gm)){if(z[1]==="end")scopes.pop();else scopes.push({kind:z[1],name:z[2]||""});}
  const ns=scopes.filter(z=>z.kind==="namespace").map(z=>z.name).join(".");
  return {name,qualified_name:(ns?ns+".":"")+name,module,kind,private:!!m[1],start_utf16:m.index,end_utf16:end,header_start_utf16:m.index,header_end_utf16:m.index+h,start_utf8:H.utf8(s.slice(0,m.index)).length,end_utf8:H.utf8(s.slice(0,end)).length,text,header,complete_body_computed_pin:G.textPin(text),complete_header_computed_pin:G.textPin(header),pin_qualification:"Computed region identities; not independent remote Git objects."};
 });
})