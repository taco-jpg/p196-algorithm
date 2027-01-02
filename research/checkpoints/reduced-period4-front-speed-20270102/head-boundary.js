// Exhaustive forced two-column head boundary cases, no variable cap enumeration.
function headBoundary(log){
 const bulk=[[5,4,4,5],[0,10,9,11],[1,1,8,8],[11,6,10,3]],head=[[1,1],[5,4],[4,9],[3,7]],P=Array.from({length:12},(_,i)=>i<10?[i,i]:i===10?[0,9]:[9,0]);
 function assert(b,s){if(!b)throw Error(s);}
 function norm(a,c){let out=[],carry=[];for(const x of a){const v=x+c;out.push(v%10);c=Math.floor(v/10);carry.push(c);}return [out,carry];}
 function enc(a,b){if(a===b)return a;if(a===0&&b===9)return 10;if(a===9&&b===0)return 11;throw Error("invalid pair");}
 function epoch(w,e,h){
   const a=w.map(x=>P[x]),lo=[a[0][0]+2],hi=[a[0][1]+1];
   for(let i=1;i<a.length;i++){lo.push(a[i-1][0]+a[i][0]);hi.push(a[i-1][1]+a[i][1]);}
   const [L]=norm(lo,0),[r,rc]=norm(hi.reverse(),e),R=r.reverse(),q=L.map((x,i)=>x+R[i]),[,lc]=norm(q,0),[,hc0]=norm(q.slice().reverse(),h),hc=hc0.reverse();
   return {overflow:rc[rc.length-1],out:q.map((x,i)=>enc(x-9*hc[i],x-9*lc[i]))};
 }
 const cases=[];
 for(let h=0;h<4;h++)for(let r=0;r<4;r++){
   let w=[...head[h],...Array.from({length:42},(_,j)=>bulk[0][(r+j+2)%4])],failure=0,tip=-1,path=[];
   for(let t=1;t<=4;t++){
     const a=epoch(w,0,0),n=w.length-4,next=a.out.slice(0,n);
     for(let k=1;k<4;k++){const b=epoch(w,k>>1,k&1);assert(a.overflow===b.overflow&&next.every((x,j)=>x===b.out[j]),"head guard disagreement");}
     path.push(next.slice(0,2));const expect=head[(h+t)%4];
     if(a.overflow||next[0]!==expect[0]||next[1]!==expect[1]){failure=t;break;}
     w=next;
     if(t===4){for(let j=0;j<w.length;j++)if(w[j]!==bulk[0][(r+j)%4])tip=j;assert(tip>=2&&tip<=8,"no ordinary defect");}
   }
   cases.push({h,r,failure,tip,path});
 }
 assert(cases.filter(x=>x.failure===0).length===9,"survival count");
 log(JSON.stringify(cases));
}
headBoundary(console.log);
