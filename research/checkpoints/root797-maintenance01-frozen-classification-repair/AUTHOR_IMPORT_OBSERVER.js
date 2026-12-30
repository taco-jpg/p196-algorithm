(function(){
 const H=(0,eval)(load("review251_hash_helper_code")+"\n({fingerprint,canon})");
 // DATA observer of import locations; production continues to use lean_source.imports.
 function strip(s){
   let out="",i=0,depth=0;
   while(i<s.length){
     if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else{if(s[i]==="\n")out+="\n";i++;}continue;}
     if(s.slice(i,i+2)==="/-"){depth=1;i+=2;continue;}
     if(s.slice(i,i+2)==="--"){const j=s.indexOf("\n",i+2);i=j<0?s.length:j;continue;}
     if(s[i]==='"'){out+='""';i++;while(i<s.length){if(s[i]==="\\"){i+=2;}else if(s[i++]==='"'){break;}}continue;}
     out+=s[i++];
   }
   return out;
 }
 return load("catalog_fix_receipt").parsed.files.map(row=>{
   const body=load("catalog_unregistered_sources")[row.path].body;
   const imports=[...strip(body).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
   const pass=H.canon(imports)===H.canon(row.imports);
   if(!pass)throw Error("comment-aware import mismatch "+row.path);
   return {name:"comment/string-aware import binding: "+row.path,pass,detail:{imports,qualification:"Bounded JavaScript DATA observer only; Python classifier not executed."}};
 });
})()
