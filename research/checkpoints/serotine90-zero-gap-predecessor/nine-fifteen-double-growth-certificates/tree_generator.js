function buildDoubleGrowthTrees(data){
 const key=s=>s.slice(2).reduce((a,b)=>2*a+b,s[0]*19+s[1]);
 const list=data.sets;
 let lines=[],records=[];const lit=s=>"⟨"+s.join(", ")+"⟩";
 const inline=a=>{if(!a.length)return "StateTree.empty";let m=Math.floor(a.length/2);return "(StateTree.node "+lit(a[m])+" "+inline(a.slice(0,m))+" "+inline(a.slice(m+1))+")";};
 for(const x of list){const a=x.states.slice().sort((a,b)=>key(a)-key(b));if(new Set(a.map(key)).size!==a.length)throw Error("keycollision:"+x.name);
 function build(a,tag){const name=x.name+"_"+tag;if(a.length<=8){lines.push("private def "+name+" : StateTree := "+inline(a)+"\n");records.push({name,leaf:true,size:a.length,states:a,set:x.name});return name;}const m=Math.floor(a.length/2),l=build(a.slice(0,m),tag+"L"),r=build(a.slice(m+1),tag+"R");lines.push("private def "+name+" : StateTree :=\n  StateTree.node "+lit(a[m])+" "+l+" "+r+"\n");records.push({name,leaf:false,size:a.length,pivot:a[m],left:l,right:r,set:x.name});return name;}
 const root=build(a,"root");lines.push("def "+x.name+" : StateTree := "+root+"\n");}
 return {source:lines.join("\n"),records,sets:list};
}
