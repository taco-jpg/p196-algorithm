function regularSixTarget(j,mask){
 const bits=Array.from({length:5},(_,i)=>(mask>>i)&1);
 const half=[18,0,...Array(j-2).fill(9),14,3+9*bits[0],4+9*bits[1],1+9*bits[2],8+9*bits[3],5+9*bits[4],6];
 const columns=half.concat(half.slice(0,-1).reverse()),cuts=[0],digits=[];
 for(const x of columns){const z=x+cuts[cuts.length-1];digits.push(z%10);cuts.push(Math.floor(z/10));}
 if(cuts.at(-1))digits.push(cuts.at(-1));
 const target=digits.map((x,i)=>x+digits[digits.length-1-i]);
 return {j,mask,bits,columns,cuts,digits,target,sourceWidth:columns.length,targetWidth:digits.length,
 targetSuffix:target.slice(j,j+7),mod11:columns.reduce((s,x,i)=>(s+(i%2?-x:x)+110)%11,0)};
}
function fullCentralFit(g,j,target){
 const key=s=>s.join(","),advance=(cur,edges)=>{const nx=new Map();for(const v of cur.values()){
  const id=g.states.findIndex(s=>key(s)===key(v.state));
  for(const e of edges)if(e.from===id){const s=e.next||g.states[e.to],k=key(s);if(!nx.has(k))nx.set(k,{state:s,path:v.path.concat(e.coefficient[0])});}
 }return nx;};
 let cur=new Map([[key(g.start),{state:g.start,path:[11,5,2,14,9]}]]),counts=[];
 for(let i=5;i<j;i++)cur=advance(cur,g.edges);
 cur=advance(cur,g.marker);counts.push({column:j,states:cur.size});
 const h=j+6;
 for(let i=j+1;i<=h;i++){
  const nx=new Map(),central=i===h;
  for(const v of cur.values()){const s=v.state;
   for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++){
    if(s[2]!==Math.floor((x+a)/10))continue;
    const R=(x+s[1])%10+(s[0]+s[2])%10;
    if(s[4]!==Math.floor((R+b)/10))continue;
    const P=(R+s[3])%10+(R+b)%10;
    if(s[6]!==Math.floor((P+c)/10))continue;
    if((P+s[5])%10+(P+c)%10!==target[i])continue;
    const ns=[x,Math.floor((x+s[1])/10),a,Math.floor((R+s[3])/10),b,Math.floor((P+s[5])/10),c];
    if(central&&(x%2||ns[1]!==Math.floor((x+ns[2])/10)||ns[3]!==ns[4]||ns[5]!==ns[6]))continue;
    const k=key(ns);if(!nx.has(k))nx.set(k,{state:ns,path:v.path.concat(x)});
   }
  }cur=nx;counts.push({column:i,states:cur.size});
 }
 return {j,counts,solutions:cur.size,example:Array.from(cur.values())[0]||null};
}
