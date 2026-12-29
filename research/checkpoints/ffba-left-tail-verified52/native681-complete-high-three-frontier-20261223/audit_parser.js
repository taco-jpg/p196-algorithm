function auditInfo(module,text){
 let ns="",stack=[],ds=new Map(),audits=[],imports=[],bodies=0;
 for(const line of text.split("\n")){
  let m=line.match(/^import\s+(\S+)/);if(m)imports.push(m[1]);
  m=line.match(/^namespace\s+(\S+)/);if(m){stack.push(ns);ns+=(ns?".":"")+m[1];continue;}
  if(/^section\b/.test(line)){stack.push(ns);continue;}
  if(/^end(?:\s|$)/.test(line)){ns=stack.pop();continue;}
  m=line.match(/^(private\s+)?(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z_0-9.']*)/);if(m){ds.set(ns+"."+m[3],!!m[1]);if(m[2]==="theorem")bodies++;}
  m=line.match(/^#print axioms\s+(\S+)/);if(m){let name=m[1],p=ns.split(".");while(!ds.has(name)&&p.length){name=p.join(".")+"."+m[1];p.pop();}if(!ds.has(name))throw Error("Unresolved audit "+name);audits.push(ds.get(name)?"_private."+module+".0."+name:name);}
 }
 if(stack.length)throw Error("Namespace stack");return {imports,bodies,audits};
}