function run(){
 const port=[],middle=[],xsix=[];let violations=0;
 for(let dt=0;dt<=18;dt++)for(let df7=0;df7<2;df7++)for(let ef7=0;ef7<2;ef7++)for(let ff7=0;ff7<2;ff7++){
  const df6=Math.floor((dt+df7)/10),et=(dt+1)%10+(14+df6)%10,ft=et%10+(et+ef7)%10;
  if(Math.floor((et+ef7)/10)!==1||Math.floor((ft+ff7)/10)!==1)continue;
  const pass=[4,13,18].includes(dt)&&[9,14].includes(et)&&ef7===1&&ft===9&&ff7===1;
  if(!pass)violations++;port.push({dt,df7,ef7,ff7,df6,et,ft,pass});
 }
 for(const t of [11,12])for(let uf7=0;uf7<2;uf7++)for(let c=0;c<2;c++)for(let f=0;f<2;f++)for(let h=0;h<2;h++){
  if(t===12&&(uf7!==1||c!==0))continue;
  const uf6=Math.floor((t+uf7)/10),r3f=10%10+(10+Math.floor((11+uf6)/10))%10,r3s=12%10+(11+uf6)%10,r3t=(t+1)%10+(t+uf7)%10;
  const b=Math.floor((r3t+c)/10),r2f=(r3f+1)%10+(r3f+Math.floor((r3s+b)/10))%10,r2s=(r3s+Math.floor((r3f+1)/10))%10+(r3s+b)%10,r2t=(r3t+Math.floor((r3s+Math.floor((r3f+1)/10))/10))%10+(r3t+c)%10;
  const e=Math.floor((r2t+f)/10),r1f=r2f%10+(r2f+Math.floor((r2s+e)/10))%10,r1s=(r2s+Math.floor(r2f/10))%10+(r2s+e)%10,r1t=(r2t+Math.floor((r2s+Math.floor(r2f/10))/10))%10+(r2t+f)%10;
  const g=Math.floor((r1t+h)/10),df=r1f%10+(r1f+Math.floor((r1s+g)/10))%10,ds=(r1s+Math.floor(r1f/10))%10+(r1s+g)%10,dt=(r1t+Math.floor(r1s/10))%10+(r1t+h)%10;
  const pass=df===13&&ds!==5&&(ds!==14||(9<=dt&&dt<=12));if(!pass)violations++;
  middle.push({t,uf7,c,f,h,uf6,r3f,r3s,r3t,b,r2f,r2s,r2t,e,r1f,r1s,r1t,g,df,ds,dt,pass});
 }
 function cell(p,g,last){const l=[0];for(const n of p)l.push(Math.floor((n+l.at(-1))/10));const q=Array(p.length+1);q[p.length]=last;for(let i=p.length-1;i>=0;i--)q[i]=Math.floor((p[i]+q[i+1])/10);if(q[0]!==g)return null;return {out:p.map((n,i)=>g?(i===0?1+n%10:(n+l[i])%10+(p[i-1]+q[i])%10):(n+l[i])%10+(n+q[i+1])%10),low:l,far:q};}
 for(let x8=0;x8<=10;x8++)for(let xf8=0;xf8<2;xf8++)for(let wf8=0;wf8<2;wf8++)for(let vf8=0;vf8<2;vf8++)for(let uf8=0;uf8<2;uf8++){
  const x=[4,9,15,5,11,15,6,x8],w=cell(x,0,xf8);if(!w)continue;const v=cell(w.out,1,wf8);if(!v)continue;const u=cell(v.out,1,vf8);if(!u)continue;const uf7=Math.floor((u.out[7]+uf8)/10);
  const pass=u.out[5]===11&&(u.out[6]===11||(u.out[6]===12&&11<=u.out[7]&&u.out[7]<=13&&uf7===1));if(!pass)violations++;xsix.push({x8,xf8,wf8,vf8,uf8,w:w.out,v:v.out,u:u.out,uf7,pass});
 }
 return {schema:"p196.selected-middle-new-scalar-check.v1",status:"FINITE_EVIDENCE_ONLY",counts:{port:port.length,middle:middle.length,xsix:xsix.length,violations},port,middle,xsix,qualification:"New explicit scalar clauses only. Existing seven/eight/nine DAGs are not recomputed; no Lean elaboration or theorem acceptance is claimed."};
}
return run;
