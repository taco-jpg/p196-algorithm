return function(input) {
 const carry=(a,z)=>Math.floor((a+z)/10),digit=(a,z)=>(a+z)%10,base=input.base,target=base.target;
 if(target.length!==5||input.tails.some(d=>d<0||d>18))throw Error("Input width/range");
 const ports=[];
 for(const[mode,parents]of [["nongrowing",base.nonOverflow],["growing",base.overflow]]){
  for(const parent of parents){if(parent.length!==5||parent[0]===0)throw Error("Parent shape");
   let x=0,y=0,start=0;
   if(mode==="growing"){const a0=target[0]<=9?target[0]+9:9;if(parent[0]!==a0)throw Error("Growing initial coefficient");x=carry(a0,0);y=1;start=1;}
   for(let i=start;i<5;i++){const zs=[0,1].filter(z=>mode==="nongrowing"?carry(parent[i],z)===y&&target[i]===digit(parent[i],x)+digit(parent[i],z):carry(parent[i-1],z)===y&&target[i]===digit(parent[i],x)+digit(parent[i-1],z));if(zs.length!==1)throw Error("Nonunique saved-row carry port");x=carry(parent[i],x);y=zs[0];}
   if(mode==="growing"&&![0,1].some(z=>carry(parent[4],z)===y))throw Error("Saved terminal port");
   ports.push({mode,parent,x,y});
  }
 }
 let extensionTests=0;
 const rows=input.tails.map(d=>{const nonOverflow=[],overflow=[];for(const p of ports)for(let a=0;a<19;a++)for(let z=0;z<2;z++){extensionTests++;if(p.mode==="nongrowing"){if(carry(a,z)===p.y&&d===digit(a,p.x)+digit(a,z))nonOverflow.push([...p.parent,a]);}else if(carry(p.parent[4],z)===p.y&&d===digit(a,p.x)+digit(p.parent[4],z)&&[0,1].some(u=>carry(a,u)===z))overflow.push([...p.parent,a]);}return{r:4,target:[...target,d],nonOverflow,overflow,predecessors:[...nonOverflow,...overflow]};});
 return{schema:"root370-sixth-column-saved-prefix-extension-v1",status:"COMPUTATIONAL_LEAN_TABLE_PENDING",baseTarget:target,ports,rows,counts:{targets:rows.length,parentEntries:rows.reduce((s,r)=>s+r.predecessors.length,0),nonOverflowEntries:rows.reduce((s,r)=>s+r.nonOverflow.length,0),overflowEntries:rows.reduce((s,r)=>s+r.overflow.length,0),savedParentPortRecoveries:ports.length,newExtensionTests:extensionTests},constructionExecutions:1,oldPrefixInverseCalls:0,newSixColumnProducerCalls:0,nativeInvocations:0};
};
