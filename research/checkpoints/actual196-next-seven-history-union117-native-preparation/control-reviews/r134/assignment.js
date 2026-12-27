function assignment(source,name){
 const m=new RegExp("^"+name+"\\s*=","m").exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length,quote=null,escaped=false,depth=0,start=i;
 for(;i<source.length;i++){
  const c=source[i];
  if(quote){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c===quote)quote=null;continue;}
  if(c==='"'||c==="'"){quote=c;continue;}
  if("[({".includes(c))depth++;
  if("])}".includes(c))depth--;
  if(c==="\n"&&depth===0)return source.slice(start,i).trim();
 }
 throw Error("Unterminated assignment "+name);
}
