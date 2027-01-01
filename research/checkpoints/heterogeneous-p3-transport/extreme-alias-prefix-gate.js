// Necessary old G F^h prefix into ANY true G alias of extreme orientation pulse.
const bit=(x,i)=>(x>>i)&1;
function solve(h){
 let F=Array.from({length:19},(_,y)=>Array.from({length:4},(_,p)=>{let l=p&1,H=p>>1,R=[];for(let q=0;q<=18;q++)for(let hp=0;hp<=1;hp++){let lp=+(q+l>=10),a=(q+l)%10,b=(q+hp)%10;if(H===+(q+hp>=10)&&a+b===y)R.push({q,lp,hp})}return R}));
 let R=[{l:0,H:1,d:1,la:0,ha:1}],counts=[],ar=0;
 for(let z of [9,1,7,2,8,0,9,1,7,2,8,0,9]){
  let S=new Map();for(let st of R){
   function dfs(t,y,l,H,la,ha){
    let lo=bit(st.l,t),hi=bit(st.H,t);
    if(t===0){let a=y-st.d;if(a<0||a>9)return;
     for(let q=0;q<=18;q++)if((q+lo)%10===a)for(let hp=0;hp<=1;hp++)if(hi===+(q+hp>=10)){
      let lp=+(q+lo>=10),b=(q+hp)%10,n={l:l|lp,H:H|hp,d:b,la,ha};S.set([n.l,n.H,n.d,n.la,n.ha].join(','),n);ar++}
    }else for(let e of F[y][lo+2*hi])dfs(t-1,e.q,l|(e.lp<<t),H|(e.hp<<t),la,ha)
   }
   for(let q=0;q<=18;q++)for(let hp=0;hp<=1;hp++){let lp=+(q+st.la>=10);if(st.ha===+(q+hp>=10)&&q-10*st.ha+lp===z)dfs(h,q,0,0,lp,hp)}
  }
  R=[...S.values()];counts.push(R.length)
 }
 return {h,counts,ar,live:R}
}
for(let h of [1,2,3,4])console.log(JSON.stringify(solve(h)));
