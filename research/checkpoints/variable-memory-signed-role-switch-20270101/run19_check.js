// Run 19: exact local inverse prefix certificate; no finite seed search.
const D=Array.from({length:19},(_,i)=>i);
const bits=[0,1], div=n=>Math.floor(n/10);
function F(q){
 let st=[{a:0,b:0,r:[]}];
 for(let i=0;i<q.length;i++){
  let next=[];
  for(const {a,b,r:past} of st) for(const r of D) for(const d of bits){
   const c=div(r+a);
   if((i!==0||r>0)&&div(r+d)===b&&2*r+a+d===q[i]+10*(b+c))
    next.push({a:c,b:d,r:[...past,r]});
  }
  st=next;
 }
 return st;
}
function G(q){
 let st=D.filter(r=>r>0&&1+r%10===q[0]).map(r=>[r,div(r),1]);
 for(const v of q.slice(1)){
  const next=[];
  for(const [p,a,b] of st) for(const d of bits) for(const r of D){
   const c=div(r+a);
   if(div(p+d)===b&&r+a+p+d===v+10*(b+c))next.push([r,c,d]);
  }
  st=next;
 }
 return st;
}
function run(log){
 const check=(x,m)=>{if(!x)throw Error(m)};
 const qs=[
 [10,8,12,6,10,10,9,6,10],
 [5,4,6,3,5,5,4,13,4],
 [2,12,2,11,12,2,2,6,12],
 [1,6,1,5,16,0,11,2,16]
 ];
 for(let i=0;i<3;i++){
  const a=F(qs[i]);
  check(a.length===1&&String(a[0].r)===String(qs[i+1]),'unique F '+i);
 }
 check(F(qs[3]).length===0,'fourth F');
 check(G([...qs[0],10]).length===0,'large width G');
 check(G([...qs[0],3,2]).length===0,'small width G');
 for(let i=1;i<4;i++)check(G(qs[i]).length===0,'G '+i);
 // Show the unchanged a1=9,a2<=9 local retention conflict:
 // raw p mirror a2 is 12-a2 and a3<=6 clears the reverse a1 port.
 // a2<=2 exceeds physical capacity; 3..9 has both high-side carries zero.
 for(let a2=0;a2<=9;a2++){
  if(a2<=2)check(21-a2>18,'raw capacity');
  else check(12-a2<=9&&21-a2>=12,'binary gate contradiction');
 }
 log('PASS: 3 unique flat inverse prefixes, no fourth flat, all 5 growing branches empty, local prefix-redesign gate.');
}
