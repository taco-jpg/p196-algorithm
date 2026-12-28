(function parseLean(s){
 let out=s.split(""),depth=0,str=false;
 for(let i=0;i<s.length;i++){
   if(depth){if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";depth++;i++;}else if(s.slice(i,i+2)==="-/"){out[i]=out[i+1]=" ";depth--;i++;}else if(s[i]!=="\n")out[i]=" ";continue;}
   if(str){if(s[i]==="\\"){i++;continue;}if(s[i]==='"')str=false;continue;}
   if(s[i]==='"'){str=true;continue;}
   if(s.slice(i,i+2)==="/-"){out[i]=out[i+1]=" ";depth=1;i++;continue;}
   if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out[i]=" ";i++;}i--;}
 }
 if(depth||str)throw Error("unclosed lexical input");
 const mask=out.join(""),ms=[...mask.matchAll(/^(private\s+)?(theorem|def|structure|macro)\s+(?:"([^"]+)"|([A-Za-z0-9_'.]+))/gm)];
 return ms.map((m,i)=>{let end=i+1<ms.length?ms[i+1].index:s.length;const ep=mask.slice(m.index,end).search(/^#print |^end /m);if(ep>=0)end=m.index+ep;const text=s.slice(m.index,end),mt=mask.slice(m.index,end);let he;if(m[2]==="macro")he=mt.indexOf("=>")+2;else if(m[2]==="structure")he=mt.indexOf("where")+5;else {he=mt.indexOf(":=")+2;if(he<2){const eq=mt.search(/\n\s*\|/);if(eq>=0)he=eq;}}if(he<2)throw Error("header "+m[0]);return{name:m[3]||m[4],kind:m[2],private:!!m[1],start_utf16:m.index,end_utf16:end,header_start_utf16:m.index,header_end_utf16:m.index+he,text,header:text.slice(0,he)};});
})
