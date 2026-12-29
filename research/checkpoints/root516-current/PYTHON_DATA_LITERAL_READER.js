function parsePythonDataLiteral(source){
 let out="",i=0;
 while(i<source.length){
  const c=source[i];
  if(c==='"'){
    let j=i+1,closed=false;
    while(j<source.length){if(source[j]==="\\"){j+=2;continue;}if(source[j]==='"'){j++;closed=true;break;}j++;}
    if(!closed)throw Error("Unclosed Python data string");const token=source.slice(i,j);JSON.parse(token);out+=token;i=j;continue;
  }
  if(/[A-Za-z_]/.test(c)){
   const token=source.slice(i).match(/^[A-Za-z_][A-Za-z0-9_]*/)[0];
   const replacements={None:"null",True:"true",False:"false"};
   if(!Object.prototype.hasOwnProperty.call(replacements,token))throw Error("Unrecognized Python data identifier: "+token);
   out+=replacements[token];i+=token.length;continue;
  }
  if(!/[\s{}\[\]:,0-9+\-.eE]/.test(c))throw Error("Unsupported Python data token");
  out+=c;i++;
 }
 return JSON.parse(out);
}
