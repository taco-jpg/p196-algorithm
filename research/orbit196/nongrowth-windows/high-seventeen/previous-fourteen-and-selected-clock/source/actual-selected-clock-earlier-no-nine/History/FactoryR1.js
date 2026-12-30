function prepare(I0,O0,G){
 const P=new Function(I0.parser+";return{decl,compact,topAt};")();
 const oldGeneric=P.decl(I0.supplier.source.raw,"theorem "+I0.supplier.endpoint);
 const g=P.decl(G.source.raw,"theorem "+G.endpoint);
 if(oldGeneric.names.length!==29||g.names.length!==31)throw Error("supplier arities");
 const oldNames=new Set(oldGeneric.names);
 const additions=g.groups.flatMap(x=>x.names.filter(n=>!oldNames.has(n)).map(n=>({name:n,type:x.type})));
 if(additions.length!==2)throw Error("two new supplier inputs required");
 for(const group of oldGeneric.groups) for(const name of group.names){
  const current=g.groups.find(x=>x.names.includes(name));
  if(!current||P.compact(current.type)!==P.compact(group.type))throw Error("changed old supplier input "+name);
 }
 const sub=s=>s.replace(/\b(m|k|j|c|b|f|a|e|d|i)\b/g,x=>({m:"mm",k:"kk",j:"jj",c:"cc",b:"bb",f:"ff",a:"aa",e:"ee",d:"dd",i:"22"}[x])).replace(/\(22-1\)/g,"21").replace(/\(22\+1\)/g,"23");
 const expectedRoom=P.compact("23<N");
 const expectedMaps=P.compact("nextColumns mm N 23=kk 23 ∧ nextColumns kk (N+1) 23=jj 23");
 const newArgs={};
 for(const a of additions){
  const t=P.compact(sub(a.type)).replace(/22\+1(?=[<)=∧]|$)/g,"23");
  if(t===expectedRoom)newArgs[a.name]="hNextRoom";
  else if(t===expectedMaps)newArgs[a.name]="hNextMaps";
  else throw Error("unmapped new supplier input "+a.name+": "+a.type);
 }
 if(new Set(Object.values(newArgs)).size!==2)throw Error("new room/maps binding");
 const I=JSON.parse(JSON.stringify(I0));
 I.schema="direct196-selected-clock-earlier-no-nine-input-v1";
 I.module="P196.Direct196Nongrowth.ActualElevenSelectedClockEarlierNoNine";
 I.endpoint="actual196_selected_clock_earlier_no_nine";
 I.parent={module:I0.module,endpoint:I0.endpoint,source:O0.source,audit:O0.audit,authority:G.parentAuthority};
 I.supplier=G;
 I.sourceOldPal=I0.sourceNewPal;I.auditOldPal=I0.auditNewPal;
 I.result=sub(g.result);
 if(I0.extra.split(I0.result).length!==2)throw Error("unique extra result");
 I.extra=I0.extra.replace(I0.result,I.result);
 const addPal=old=>{const p=P.topAt(old,"→");if(p<0)throw Error("Pal implication");return old.slice(0,p).trim()+" → ("+old.slice(p+1).trim()+") ∧ ("+I.extra+")";};
 I.sourceNewPal=addPal(I.sourceOldPal);I.auditNewPal=addPal(I.auditOldPal);
 I.projectionBase=[1];
 I.imports=[I0.module,G.module,"P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"];
 const oldCall=I0.calls.find(x=>x.arity===29),argMap=Object.fromEntries(oldGeneric.names.map((n,k)=>[n,oldCall.arguments[k]]));
 Object.assign(argMap,newArgs);
 const args31=g.names.map(n=>{if(!(n in argMap))throw Error("missing argument "+n);return argMap[n];});
 let proof=I0.proof.replace(I0.parent.module.split(".").at(-1)+"."+I0.parent.endpoint,I0.module.split(".").at(-1)+"."+I0.endpoint);
 const block="  have hExisting := hCut hPal\n  refine ⟨hExisting,?_⟩\n";
 if(proof.split(block).length!==2)throw Error("parent Pal proof slot");
 proof=proof.replace(block,"  have hWholeExisting := hCut hPal\n  refine ⟨hWholeExisting,?_⟩\n  have hExisting := hWholeExisting.1\n");
 if(proof.split(I0.result).length!==2)throw Error("proof result slot");
 proof=proof.replace(I0.result,I.result);
 const end="  exact\n    "+I0.supplier.module.split(".").at(-1)+"."+I0.supplier.endpoint;
 const endAt=proof.lastIndexOf(end);if(endAt<0)throw Error("final29 call");
 const transport="  have hNextRoom : 22+1<N := by omega\n  have hNextMaps :\n      nextColumns mm N (22+1)=kk (22+1) ∧\n      nextColumns kk (N+1) (22+1)=jj (22+1) :=\n    ⟨hMK 23 (by omega),hKJ 23 (by omega)⟩\n";
 const lines=[];for(let k=0;k<args31.length;k+=8)lines.push("      "+args31.slice(k,k+8).join(" "));
 proof=proof.slice(0,endAt)+transport+"  exact\n    "+G.publicNamespace+"."+G.endpoint+"\n"+lines.join("\n")+"\n";
 I.proof=proof;
 I.calls=[
 {endpoint:I0.module.split(".").at(-1)+"."+I0.endpoint,arity:24,arguments:I0.calls.find(x=>x.arity===24).arguments},
 {endpoint:G.publicNamespace+"."+G.endpoint,arity:31,arguments:args31}
 ];
 I.primaryArguments=55;I.newPointMapArguments=4;
 I.transportFragment=transport;
 I.note="Preserve the entire previous actual29 result and conditional clock map. Apply the selected full31 supplier at22 with next-room23<N derived from27≤N and the same canonical M→K/K→J point maps at23. Retain the whole29 result plus its new common phase and seven correlated rows. No new original caller, guard, total digit equality, or tail premise is added.";
 return I;
}
