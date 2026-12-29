function parseExactPythonLiteral(text){
 let out="",quoted=false,escape=false;
 for(let i=0;i<text.length;){
  const c=text[i];
  if(quoted){out+=c;i++;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}
  if(c==='"'){quoted=true;out+=c;i++;continue;}
  if(/[A-Za-z_]/.test(c)){
   const m=text.slice(i).match(/^[A-Za-z_][A-Za-z0-9_]*/)[0];
   if(!["True","False","None"].includes(m))throw Error("Unexpected bare Python identifier");
   out+=({True:"true",False:"false",None:"null"})[m];i+=m.length;
  }else{out+=c;i++;}
 }
 if(quoted)throw Error("Unclosed exact Python literal");
 return JSON.parse(out);
}
