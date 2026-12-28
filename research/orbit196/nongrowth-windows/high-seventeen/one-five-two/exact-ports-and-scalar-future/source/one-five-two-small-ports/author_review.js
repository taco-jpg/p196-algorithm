function review(input){
const {H,U,T}=new Function(input.engine+input.parser+"return {H,U,T};")();
const checks=[];const check=(name,ok)=>{checks.push({name,ok:!!ok});if(!ok)throw Error(name);};
for(const [role,obj]of Object.entries(input.artifacts))U.exactPin(obj.raw,obj.pin,role);
const old=input.artifacts.original.raw,source=input.artifacts.selected.raw,audit=input.artifacts.audit.raw,oldAudit=input.artifacts.original_audit.raw;
const n="high_seventeen_one_five_two_small";const os=U.signature(old,n),ns=U.signature(source,n),ps=U.signature(source,n+"_ports"),cs=U.signature(source,n+"_core");
check("old public header literal",os.header===ns.header);
check("both public full30",[ns,ps].every(s=>s.names.length===30));
check("all new endpoint binder groups literal",os.binderText===ps.binderText&&os.binderText===cs.binderText);
check("old audit literal prefix",audit.startsWith(oldAudit));
check("common core old result exact",T.compact(T.at(cs.returnType,[1]))===T.compact(os.returnType));
check("common core new result exact",T.compact(T.at(cs.returnType,[2]))===T.compact(ps.returnType));
const oldDecl=U.decl(old,n),newCore=U.decl(source,n+"_core");
const oldBody=oldDecl.slice(oldDecl.indexOf(":= by"));
const newBody=newCore.slice(newCore.indexOf(":= by"));
const packaged=input.oldEnd.replace("exact ⟨","exact ⟨⟨")+",hNextPorts.2.2.2.2⟩";
check("exact original proof recovered by inverse packaging",newBody.replace(packaged,input.oldEnd)===oldBody);
check("no old proof replay or duplicate",source.split("have hNextPorts :").length===2);
const localPorts=old.match(/have hNextPorts : ([\s\S]*?) := by omega/)[1];
const suffix=T.at(localPorts,[2,2,2,2]);check("new ports are exact existing local suffix",T.compact(suffix)===T.compact(ps.returnType));
const atomPaths=[[1],[2,1],[2,2,1],[2,2,2,1],[2,2,2,2,1],[2,2,2,2,2,1],[2,2,2,2,2,2,1],[2,2,2,2,2,2,2]];
const expected=["carry k (i+2)=0","carry j (i+2)=0","carry c (i+2)=1","carry b (i+2)=1","backCarry k (N+1) (i+2)=1","backCarry j (N+1) (i+2)=0","backCarry c (N+1) (i+2)=0","backCarry b (N+1) (i+2)=0"];
atomPaths.forEach((p,i)=>check("exact port "+i,T.compact(T.at(ps.returnType,p))===T.compact(expected[i])));
for(const [name,projection]of [[n,1],[n+"_ports",2]]){const decl=U.decl(source,name),sig=U.signature(source,name);check(name+" exact same30 core application",decl.slice(decl.indexOf(":= by")).trim()===":= by\n  exact ("+n+"_core "+sig.names.join(" ")+")."+projection);}
const privates=[...old.matchAll(/private theorem (\w+)/g)].map(x=>x[1]);for(const name of privates)check("literal old private "+name,U.decl(old,name)===U.decl(source,name));
check("no forbidden proof placeholders",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"")));
return{schema:"p196-root370-ports-exposure-author-review-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,passed:checks.length,old_arities:[30],new_arities:[30,30],new_arithmetic_arguments:0,proof_inverse_exact:true,source:input.artifacts.selected.pin,audit:input.artifacts.audit.pin,native:0,P196:"UNDECIDED"};}