(function(){
 function extract(text,name){
  const re=new RegExp("^"+name+" = ","m"),m=re.exec(text);if(!m)throw Error("Missing constant "+name);let i=m.index+m[0].length,start=i,depth=0,q=null,escape=false;
  for(;i<text.length;i++){const c=text[i];if(q){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===q)q=null;continue;}if(c==='"'||c==="'"){q=c;continue;}if(c==="["||c==="{")depth++;else if(c==="]"||c==="}")depth--;if(depth<0)throw Error("Unbalanced constant "+name);if(c==="\n"&&depth===0)break;}
  const raw=text.slice(start,i).trimEnd();let json="",p=0,inQuote=null,esc=false;
  while(p<raw.length){const c=raw[p];if(inQuote){json+=c;p++;if(esc)esc=false;else if(c==="\\")esc=true;else if(c===inQuote)inQuote=null;continue;}if(c==='"'){inQuote=c;json+=c;p++;continue;}const tok=/^(True|False|None)\b/.exec(raw.slice(p));if(tok){json+=({True:"true",False:"false",None:"null"})[tok[1]];p+=tok[1].length;}else{json+=c;p++;}}
  return{raw,start_utf16:start,end_utf16:i,value:JSON.parse(json)};
 }
 return{extract};
})()
