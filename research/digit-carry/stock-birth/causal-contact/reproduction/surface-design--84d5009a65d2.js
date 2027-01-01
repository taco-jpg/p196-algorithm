(R,{U=4000,E=4000}={})=>{
function carry(q,c){let m=q.length,L=Array(m+1).fill(0),H=Array(m+1).fill(0),lo=Array(m),hi=Array(m);for(let i=0;i<m;i++){let z=q[i]+L[i];L[i+1]=Math.floor(z/10);lo[i]=z%10}let cd=c==null?null:(c+L[m])%10;H[m]=c==null?L[m]:Math.floor((c+L[m])/10);for(let i=m-1;i>=0;i--){let z=q[i]+H[i+1];H[i]=Math.floor(z/10);hi[i]=z%10}let g=H[0],y=q.map((_,i)=>lo[i]+(g?(i?hi[i-1]:1):hi[i]));let z;if(c==null){z=g?2*hi[m-1]:null}else if(g){z=null;y.push(cd+hi[m-1])}else z=2*cd;return {q:y,c:z,g,L,H,lo,hi}}
function start(u,e){let q=R.last.q.slice(),[p0,p1]=R.cuts;q.splice(p1,0,...Array(e).fill(0));q.splice(p0,0,...Array(u).fill(18));return {q,c:R.last.c}}
function runs(q,n=4){let a=[];for(let i=0;i<q.length;){let j=i+1;while(j<q.length&&q[j]===q[i])j++;if(j-i>=n&&[0,9,18].includes(q[i]))a.push([i,j,q[i],j-i]);i=j}return a}
function midRun(q,i,x){if(q[i]!==x)return null;let l=i,r=i+1;while(l>0&&q[l-1]===x)l--;while(r<q.length&&q[r]===x)r++;return [l,r,r-l]}
let S=start(U,E),q=S.q,c=S.c,idx=R.cuts[0]+Math.floor(U/2),L0=131+U,Z0=955+E,ml=0,mz=0,events=[],chosen=[],firstChange=null;
for(let t=0;;t++){
 let A=midRun(q,idx,18),j=q.length;while(j>0&&q[j-1]===0)j--;let B=q.length-j;
 if(A===null||B<4||c!==null&&c!==0){return {scope:"stopped at protected marker loss",t,A,B,c,events,chosen,firstChange}}
 let l=L0-A[2],z=Z0-B,s=carry(q,c);if(s.g!==+((t+447)%4===0)&&firstChange===null)firstChange={t,g:s.g,head:q.slice(0,8)}; // endpoint age9+442, original phase (442+5)%4=3
 ml=Math.max(ml,l);mz=Math.max(mz,z);
 if(t%256===0)events.push({t,l,z,ml,mz,c,g:s.g,head:q.slice(0,4)});
 if(l>=127&&z>=951&&l===ml&&z===mz){let u=l+4-131,e=z+4-955;chosen.push({t,u,e,l,z,A,B,c,g:s.g});return {scope:"first simultaneous record-loss contact surface",events,chosen,firstChange}}
 if(l>=U-10||z>=E-10)return {scope:"trial buffer budget exhausted before synchronous residual",t,events,chosen,firstChange,l,z};
 q=s.q;c=s.c
}
}