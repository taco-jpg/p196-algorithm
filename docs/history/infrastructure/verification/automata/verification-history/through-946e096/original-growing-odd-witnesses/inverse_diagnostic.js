function growInverse(a,b,c,n){
 const key=(s)=>[s.l,s.h,s.d,s.mod,s.low].join(",");
 let states=new Map();
 for(let p=1;p<=18;p++)for(let h=0;h<=1;h++){
  if(Math.floor((p+h)/10)!==1||p%10+1!==a)continue;
  const s={l:Math.floor(p/10),h,d:(p+h)%10,mod:p%3,low:p<=9?1:0,path:[p]};states.set(key(s),s);
 }
 for(let i=0;i<n;i++){const next=new Map();for(const s of states.values())for(let p=0;p<=18;p++)for(let h=0;h<=1;h++){
  if(Math.floor((p+h)/10)!==s.h||(p+s.l)%10+s.d!==9)continue;
  const t={l:Math.floor((p+s.l)/10),h,d:(p+h)%10,mod:(s.mod+p)%3,low:s.low||(p<=9?1:0),path:s.path.concat(p)};if(!next.has(key(t)))next.set(key(t),t);
 }states=next;}
 for(const s of states.values())for(let p=0;p<=18;p++)for(let h=0;h<=1;h++){
  if(Math.floor((p+h)/10)!==s.h||(p+s.l)%10+s.d!==b||Math.floor((p+s.l)/10)!==h||2*((p+h)%10)!==c)continue;
  if((s.mod+p)%3===0||!(s.low||p<=9))continue;
  return s.path.concat(p);
 }return null;
}
function direct(xs){
 const q=xs.concat(xs.slice().reverse()),d=[];let f=0;for(const p of q){const z=p+f;d.push(z%10);f=Math.floor(z/10);}if(f)d.push(f);
 const r=d.map((v,i)=>v+d[d.length-1-i]);return {carry:f,pairs:r.slice(0,Math.floor(r.length/2)),center:r.length%2?r[Math.floor(r.length/2)]:null};
}
const rows=[];for(const [sum,c]of[[14,10],[16,14],[17,16]])for(let a=1;a<=9;a++){const b=sum-a;if(b<0||b>8)continue;for(const n of[1,3,5]){const xs=growInverse(a,b,c,n);let verified=false;if(xs){const got=direct(xs);verified=got.carry===1&&got.center===c&&JSON.stringify(got.pairs)===JSON.stringify([a,...Array(n).fill(9),b]);}rows.push({a,b,c,n,predecessor:xs,direct_verified:verified});}}
return rows;
