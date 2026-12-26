function searchTenToFixedQ(target,inverse,realize,nodeLimit=20000){
 const stack=[{row:target,depth:10,entered:false,candidates:null,index:0}],dead=new Set(),visited=[],edges=[];let expanded=0,truncated=false,solution=null,leaves=0;
 while(stack.length&&expanded<nodeLimit&&!solution){
  const f=stack[stack.length-1],key=f.depth+":"+f.row.join(",");
  if(dead.has(key)){stack.pop();continue;}
  if(!f.entered){
   f.entered=true;expanded++;visited.push({depth:f.depth,row:f.row});
   if(f.depth===0){leaves++;const w=realize(f.row,20);if(w&&w.firstPalindrome===20){solution={witness:w,chain:stack.map(x=>x.row).reverse()};break;}dead.add(key);stack.pop();continue;}
   const z=inverse(f.row,20000);if(z.truncated){truncated=true;break;}f.candidates=z.rows;f.index=0;
  }
  if(f.index<f.candidates.length){const p=f.candidates[f.index++];edges.push({from:key,to:(f.depth-1)+":"+p.row.join(","),growth:p.growth});stack.push({row:p.row,depth:f.depth-1,entered:false,candidates:null,index:0});}
  else {dead.add(key);stack.pop();}
 }
 return{schema:"p196-new-width34-fixed-q-ten-history-search-v1",target,depth:10,node_limit:nodeLimit,expanded,leaves,truncated,node_cap_reached:!solution&&stack.length>0&&expanded>=nodeLimit,complete:stack.length===0,solution,visited,edges,dead:[...dead],resume_stack:stack,lean_verified:false,original196_attachment:false};
}
