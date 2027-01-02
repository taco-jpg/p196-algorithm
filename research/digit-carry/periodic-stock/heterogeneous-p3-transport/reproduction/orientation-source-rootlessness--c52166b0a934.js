// Exact necessary prefix language for prior G F^h into orientation source.
// Positive head9 forces h<=3. True center and full safety omitted conservatively.
const assert=(x,m)=>{if(!x)throw Error(m)};
const bit=(x,i)=>(x>>i)&1;
function check(h){
 let start={l:0,H:1,d:1},R=[start],counts=[],ar=0;
 let F=Array.from({length:19},(_,y)=>Array.from({length:4},(_,p)=>{
  let l=p&1,H=p>>1,res=[];
  for(let q=0;q<=18;q++)for(let hp=0;hp<=1;hp++){let lp=+(q+l>=10),a=(q+l)%10,b=(q+hp)%10;if(H===+(q+hp>=10)&&a+b===y)res.push({q,lp,hp})}
  return res;
 }));
 for(let y of [9,14,4,9,14,4,9]){
  let S=new Map();
  for(let st of R){
   function dfs(t,y,l,H){
    let lo=bit(st.l,t),hi=bit(st.H,t);
    if(t===0){
     let a=y-st.d;if(a<0||a>9)return;
     for(let q=0;q<=18;q++)if((q+lo)%10===a)for(let hp=0;hp<=1;hp++)if(hi===+(q+hp>=10)){
      let lp=+(q+lo>=10),b=(q+hp)%10,n={l:l|lp,H:H|hp,d:b};S.set([n.l,n.H,n.d].join(','),n);ar++;
     }
    }else for(let e of F[y][lo+2*hi])dfs(t-1,e.q,l|(e.lp<<t),H|(e.hp<<t));
   }dfs(h,y,0,0);
  }
  R=[...S.values()];counts.push(R.length)
 }
 assert(R.length===0,'unexpected prefix survival');
 return {h,counts,ar};
}
let r=[1,2,3].map(check);console.log(JSON.stringify({r,scope:'all widths, any full continuation; no terminal needed'}));
