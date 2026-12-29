function parseDecl(body,name) {
 const marker=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"\\b","m");
 const m=marker.exec(body);if(!m)throw Error("Missing declaration "+name);
 const start=m.index+m[0].length;let stack=[],params=[],group=-1,typeAt=-1,bodyAt=-1;
 for(let i=start;i<body.length;i++){let c=body[i];
  if(!stack.length&&c===":"&&body[i+1]==="="){bodyAt=i;break;}
  if(!stack.length&&c===":"&&typeAt<0){typeAt=i;continue;}
  if("({[".includes(c)){if(!stack.length&&typeAt<0)group=i;stack.push(c);}
  else if(")}]".includes(c)){if(!stack.length)throw Error("Unbalanced "+name);const p=stack.pop();if("({[".indexOf(p)!==")}]".indexOf(c))throw Error("Mismatched "+name);if(!stack.length&&typeAt<0&&group>=0){params.push(body.slice(group,i+1));group=-1;}}
 }
 if(typeAt<0||bodyAt<0)throw Error("Incomplete "+name);
 return {params,header:body.slice(start,typeAt).trim(),type:body.slice(typeAt+1,bodyAt).trim(),body:body.slice(bodyAt+2,body.search(new RegExp("^#check "+name+"\\b","m"))>bodyAt?body.search(new RegExp("^#check "+name+"\\b","m")):bodyAt+2000)};
}
