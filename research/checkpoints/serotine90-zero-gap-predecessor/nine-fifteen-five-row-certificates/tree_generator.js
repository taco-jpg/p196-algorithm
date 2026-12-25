function buildFiveTrees(data){
 const c=data.candidates.find(v=>v.rg===1&&v.qg===0);
 const cv=s=>[s[0],s[3],s[2],...s.slice(5)];
 const key=s=>s.slice(3).reduce((a,b)=>2*a+b,(2*s[0]+s[1])*19+s[2]);
 const list=[...c.initial_frontiers.map(x=>({name:"cut"+x.cut,states:x.states.map(cv)})),{name:"stableNine",states:c.invariant.states.map(cv)},...c.invariant.suffix.slice(0,6).map((x,i)=>({name:"afterTail"+(i+1),states:x.states.map(cv)}))];
 let lines=[],records=[];const lit=s=>"⟨"+s.join(", ")+"⟩";
 const inline=a=>{if(!a.length)return "StateTree.empty";let m=Math.floor(a.length/2);return "(StateTree.node "+lit(a[m])+" "+inline(a.slice(0,m))+" "+inline(a.slice(m+1))+")";};
 for(const x of list){const a=x.states.slice().sort((a,b)=>key(a)-key(b));if(new Set(a.map(key)).size!==a.length)throw Error("keycollision:"+x.name);
 function build(a,tag){const name=x.name+"_"+tag;if(a.length<=8){lines.push("private def "+name+" : StateTree := "+inline(a)+"\n");records.push({name,leaf:true,size:a.length,states:a,set:x.name});return name;}const m=Math.floor(a.length/2),l=build(a.slice(0,m),tag+"L"),r=build(a.slice(m+1),tag+"R");lines.push("private def "+name+" : StateTree :=\n  StateTree.node "+lit(a[m])+" "+l+" "+r+"\n");records.push({name,leaf:false,size:a.length,pivot:a[m],left:l,right:r,set:x.name});return name;}
 const root=build(a,"root");lines.push("def "+x.name+" : StateTree := "+root+"\n");}
 return {source:lines.join("\n"),records,sets:list};
}
