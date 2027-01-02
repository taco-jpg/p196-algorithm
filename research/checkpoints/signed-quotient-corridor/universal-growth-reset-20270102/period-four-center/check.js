
function norm(vals,rev=false){let a=0,C=[],inl=[],out=[];let p=vals.length;let idx=[...Array(p).keys()];if(rev)idx.reverse();for(let i of idx)a=Math.floor((vals[i]+a)/10);for(let i of idx){inl[i]=a;out[i]=(vals[i]+a)%10;a=Math.floor((vals[i]+a)/10);C[i]=a}return {out,C,inl}}
function map(x,y){let p=x.length,u=x.map((v,i)=>v+x[(i+p-1)%p]),v=y.map((z,i)=>z+y[(i+p-1)%p]),l=norm(u),h=norm(v,true),q=l.out.map((v,i)=>v+h.out[i]),a=norm(q),b=norm(q,true);return {x:q.map((v,i)=>v-9*b.C[i]),y:q.map((v,i)=>v-9*a.C[i]),q,u,v,l,h,a,b}}
const phases=[
 [[5,4,4,5],[5,4,4,5]],
 [[0,0,9,9],[0,9,9,0]],
 [[1,1,8,8],[1,1,8,8]],
 [[9,6,0,3],[0,6,9,3]]
],maps=phases.map(([x,y])=>map(x,y));
function center(t,nmod,odd,c){
 const [x,y]=phases[t],p=maps[t],n=12+nmod,i0=n-8,m=n-i0;
 let carry=p.l.inl[i0%4],low=[],high=[];
 function add(s){let z=s+carry;carry=Math.floor(z/10);return z%10}
 for(let i=i0;i<n;i++)low.push(add(x[i%4]+x[(i+3)%4]));
 let centerDigit=null;
 if(!odd)centerDigit=add(x[(n-1)%4]+y[(n-1)%4]);
 else {low.push(add(x[(n-1)%4]+c));high.push(add(y[(n-1)%4]+c));}
 for(let i=n-1;i>=i0;i--)high.push(add(y[i%4]+y[(i+3)%4]));
 high.reverse();
 let q=low.map((d,i)=>d+high[i]);
 // q before slice's final strict resets is unaffected; verify first period agreement.
 if(q.slice(0,4).some((v,j)=>v!==p.q[(i0+j)%4]))throw Error('boundary not isolated');
 carry=p.a.inl[i0%4];let lo=[],hi=[];
 for(let qv of q){add(qv);lo.push(carry)}
 let newCenter=null;
 if(centerDigit!==null){add(2*centerDigit);newCenter=2*centerDigit-9*carry}
 for(let i=q.length-1;i>=0;i--){add(q[i]);hi.push(carry)}
 hi.reverse();
 let nx=q.map((v,i)=>v-9*hi[i]),ny=q.map((v,i)=>v-9*lo[i]);
 let ok=nx.every((v,j)=>v===p.x[(i0+j)%4])&&ny.every((v,j)=>v===p.y[(i0+j)%4]);
 return {ok, next:ok?[(t+1)%4,(nmod+odd)%4,1-odd,newCenter]:null, q,nx,ny,newCenter, low,high}
}
const records=maps.map((p,t)=>{
 let q=p.q,a=p.a,b=p.b,r=q.map((_,i)=>a.out[i]+b.out[(i+3)%4]),f=norm(r),g=norm(r,true),next=f.out.map((v,i)=>v+g.out[i]);
 if(next.join(',')!==maps[(t+1)%4].q.join(','))throw Error('F periodic mismatch');
 return {q,r,a,b,f,g}
});
function eOne(t,phase,j){
 let i=t%4,Q=[0,11,17,14][i],u=[0,1,1,1][i],v=u,R=[5,8,16,9][i],U=[0,0,1,1][i],V=U,v3F=V,
  P=records[(t+phase)%4],R4=P.r[j],u4in=P.a.inl[j],v4=P.b.C[j],U4in=P.f.inl[j],V4=P.g.C[j],lo4=P.a.out[j],out=[];
 for(let q=0;q<=18;q++){
  let u3=Math.floor((q+u)/10),v3=Math.floor((q+v4)/10);
  if(u3!==u4in||Math.floor((Q+v3)/10)!==v)continue;
  if(lo4+q+v4-10*v3!==R4)continue;
  let r3=q+u-10*u3+Q+v3-10*v;
  let f3=Math.floor((r3+U)/10),g3=Math.floor((r3+V4)/10);
  if(f3!==U4in||g3!==v3F||Math.floor((R+g3)/10)!==V)continue;
  let qn=2*r3+U+V4-10*(f3+g3);
  out.push([q,qn])
 }
 return out
}

function req(x,s){if(!x)throw Error(s)}
const states=[[0,0,0,null],[1,0,1,0],[2,1,0,null],[3,1,1,6],[0,2,0,null],[1,2,1,9],[2,3,0,null],[3,3,1,3]];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),F=n=>n+BigInt(String(n).split('').reverse().join(''));
for(let t=0;t<4;t++){req(same(maps[t].x,phases[(t+1)%4][0])&&same(maps[t].y,phases[(t+1)%4][1]),'periodic loop')}
for(let i=0;i<8;i++){
 let r=center(...states[i]);req(r.ok&&same(r.next,states[(i+1)%8]),'exact center cycle')
}
let checks=0;
for(let a of states)for(let n0 of [12,20]){
 let [t,nmod,odd,c]=a,n=n0+nmod,[x,y]=phases[t],low=[],high=[];
 for(let i=0;i<n;i++){low.push(i<2?8:x[i%4]);high.push(i<2?8:y[i%4])}
 let D=BigInt(high.join('')+(odd?String(c):'')+low.reverse().join('')),W=11n*D,Y=F(W),Z=F(Y),D1=Z/11n;
 req(String(W).length===String(D).length+1&&String(Y).length===String(W).length+1&&String(Z).length===String(Y).length&&Z%11n===0n&&String(D1).length===String(D).length+1,'true width')
 let ds=String(D1).split('').map(Number),h=Math.floor(ds.length/2),p=maps[t];
 req(ds.length%2===1-odd,'parity');
 if(ds.length%2)req(ds[h]===center(...a).newCenter,'center');
 for(let i=h-4;i<h;i++)req(ds[i]===p.y[i%4]&&ds.at(-1-i)===p.x[i%4],'physical innermost pairs');
 for(let z of [W,Y,Z])req(z!==BigInt(String(z).split('').reverse().join('')),'nonpal');
 checks++;
}
let capAlignments=0;
for(let phase=0;phase<4;phase++)for(let j=0;j<4;j++){
 let E=Array.from({length:4},(_,t)=>eOne(t,phase,j));
 req(E.some(row=>!row.length),'one-column interpolation must fail');
 capAlignments++;
}
console.log(JSON.stringify({periodicPhases:4,centerCycle:8,literalControls:checks,oneColumnAlignmentsRejected:capAlignments}));
