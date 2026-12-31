function deriveGuard26Workflow(i){
 let s=i.before;const operations=[];
 const all=(a,b,label)=>{if(!s.includes(a))throw Error("Missing "+label);let p=0;while((p=s.indexOf(a,p))>=0){operations.push({offset_utf16:p,before:a,after:b,label});s=s.slice(0,p)+b+s.slice(p+a.length);p+=b.length;}};
 all("guard25","guard26","Current workflow, paths and isolated output");
 all("with38 copied providers and seven sources","with39 copied providers and six sources","Workflow scope");
 all("Copy38 saved qualified providers, compile seven sources and audit88 types","Copy39 saved qualified providers, compile six sources and audit78 types","Step scope");
 const line=s.match(/^          CONTROLLER_PIN=.*$/m)[0];
 all(line,"          CONTROLLER_PIN="+JSON.stringify(i.controller),"Exact disabled controller");
 return{source:s,operations};
}
