// All-width adversarial exterior carry game; no fixed-width simulation.
function prefixStudy(){
 const P53=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9];
 const P11=[1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4];
 const encode=q=>String.fromCharCode(...q.map(x=>65+x));
 const decode=s=>Array.from(s,x=>x.charCodeAt(0)-65);
 function edges(s){
   const q=decode(s),k=q.length,out=[];
   for(let tail=0;tail<=1;tail++){
     let l=0,h=tail;const L=[],H=[];
     for(let i=0;i<k;i++){L[i]=(q[i]+l)%10;l=Math.floor((q[i]+l)/10);}
     for(let i=k-1;i>=0;i--){H[i]=(q[i]+h)%10;h=Math.floor((q[i]+h)/10);}
     const high=h?[1,...H.slice(0,-1)]:H;
     const next=encode(L.map((v,i)=>v+high[i])),safe=L.some((v,i)=>v!==high[i]);
     out.push({next,safe,g:h,tail});
   }
   return out;
 }
 function explore(q,cap){
   const seed=encode(q),nodes=[seed],index=new Map([[seed,0]]),parent=[null];let pos=0;
   let same=0,grows=0;
   while(pos<nodes.length){
     const u=nodes[pos],es=edges(u);same+=Number(es[0].next===es[1].next);grows+=es[0].g+es[1].g;
     for(const e of es){
       if(!e.safe){let path=[{tail:e.tail,from:decode(u),to:decode(e.next),safe:false}];let j=pos;while(parent[j]){let p=parent[j];path.push({tail:p.tail,from:decode(nodes[p.from]),to:decode(nodes[j]),safe:true});j=p.from;}return {status:"abstract unsafe",visited:nodes.length,expanded:pos+1,depth:path.length,path:path.reverse()};}
       if(!index.has(e.next)){index.set(e.next,nodes.length);nodes.push(e.next);parent.push({from:pos,tail:e.tail});if(nodes.length>cap)return {status:"budget",visited:nodes.length,expanded:pos+1,same,grows};}
     }
     pos++;
   }
   return {status:"CLOSED",visited:nodes.length,expanded:pos,same,grows,nodes:nodes.map(decode)};
 }
 const results=[];
 for(const [name,p] of [["P53",P53],["P11",P11]])for(const k of [2,3,4,5,6,8,10,12,16,20,p.length].filter((k,i,a)=>a.indexOf(k)===i)){
   const z=explore(p.slice(0,k),k<=8?100000:150000);results.push({name,k,...z});if(z.status==="CLOSED")return {results,success:true};
 }
 return {results,success:false};
}
const r=prefixStudy();console.log(JSON.stringify(r,null,2));
