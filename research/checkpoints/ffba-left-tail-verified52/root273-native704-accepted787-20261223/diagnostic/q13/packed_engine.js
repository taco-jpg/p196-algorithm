function packedMemo(nodes=[]){
 const memo=new Map(nodes.map((n,i)=>[JSON.stringify(n.slice(0,7)),i]));
 function pp(ys,seed,l,i,r,s,p){
  const state=[ys,seed,l,i,r,s,p],key=JSON.stringify(state);if(memo.has(key))return memo.get(key);
  const edges=[];let count=ys.length?0:1;
  if(ys.length)for(const a of(seed.length?[seed[0]]:Array.from({length:19},(_,j)=>j)))for(const b of[0,1])for(const c of[0,1]){
   const g=(a+l)%10+(a+b)%10;
   if(Math.floor((a+b)/10)===r&&Math.floor((g+c)/10)===s&&(g+i)%10+p===ys[0]){
    const child=pp(ys.slice(1),seed.slice(1),Math.floor((a+l)/10),Math.floor((g+i)/10),b,c,(g+c)%10);
    edges.push([a,b,c,g,child]);count+=nodes[child][8];
   }
  }
  if(!Number.isSafeInteger(count))throw Error("row count");
  const id=nodes.length;nodes.push([...state,edges,count]);memo.set(key,id);return id;
 }
 function* rows(id){const n=nodes[id];if(!n[0].length){yield [];return;}for(const b of n[7])for(const t of rows(b[4]))yield[b[0],...t];}
 function inv(ys,seed,l,r,p){return[pp(ys,seed,l,0,r,0,p),pp(ys,seed,l,0,r,1,p+1)];}
 return{nodes,pp,inv,rows};
}