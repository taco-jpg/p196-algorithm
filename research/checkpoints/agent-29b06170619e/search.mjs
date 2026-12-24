import fs from 'node:fs';
const frames=JSON.parse(fs.readFileSync(new URL('./frames.json',import.meta.url),'utf8'));

const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
const norm=(a,c)=>{const d=[];for(const x of a){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];};
const F=(q,g)=>{const p=q.length;return q.map((x,i)=>g?(x-(x>=10?9:0))+(q[(i+p-1)%p]-(q[(i+p-1)%p]>=10?9:0)):2*x-20*(x>=10?1:0)+(q[(i+p-1)%p]>=10?1:0)+(q[(i+1)%p]>=10?1:0));};
const rot=(a,s)=>a.slice(s%a.length).concat(a.slice(0,s%a.length));
function schedule(root,cut){let q=rot(root,cut),rows=[q];for(let t=0;t<228;t++){q=rot(F(q,t%2===0),frames[t%76].move);rows.push(q);}if(!eq(rows[0],rows[228]))throw Error('bulk closure');return rows;}
function mkFrame(t,w,v,side){const f={...frames[t%76]},p=w.length;
 const cL=+(w[p-1]>=10),cR=+(w[0]>=10),lowB=(w[0]+cL)%10,highB=(w[0]+ +(w[1]>=10))%10,highA=(w[p-1]+cR)%10;
 if(side==='L'){f.highIn=cR;f.lowHead0=f.lowHead1=[lowB];f.highRight0=f.highRight1=Array(f.highRight0.length).fill(highB);f.suffix0=f.suffix1=true;f.targetRight=Array(f.targetRight.length).fill(v[0]);}
 else{f.lowIn=cL;f.highLeft0=f.highLeft1=Array(f.highLeft0.length).fill(highA);f.prefix0=f.prefix1=true;f.targetLeft=Array(f.targetLeft.length).fill(v[p-1]);}
 return f;}
function step(q,t,rows,side){const w=rows[t],v=rows[t+1],f=mkFrame(t,w,v,side),Q=side==='L'?q.concat(w):w.concat(q);
 const [ld,l]=norm(Q,f.lowIn),[hd,h]=norm([...Q].reverse(),f.highIn);
 if(!(h?f.prefix1:f.prefix0)||!(l?f.suffix1:f.suffix0))return null;
 const a=ld.concat(l?f.lowHead1:f.lowHead0),b=(h?f.highLeft1:f.highLeft0).concat(hd.reverse(),l?f.highRight1:f.highRight0);
 if(a.length!==b.length)throw Error('window length');
 const out=a.map((x,i)=>x+b[i]),L=f.targetLeft.length,R=f.targetRight.length;
 if(!eq(out.slice(0,L),f.targetLeft)||(R>0&&!eq(out.slice(out.length-R),f.targetRight)))return null;
 const Z=out.slice(L,out.length-R),p=w.length;
 if(side==='L'){if(!eq(Z.slice(Z.length-p),v))return null;return Z.slice(0,Z.length-p);}
 else{if(!eq(Z.slice(0,p),v))return null;return Z.slice(p);}}
function search(width,cut,side,start,end){
 const rows=schedule([6,8,4],cut),hist={},best=[],witnesses=[];let max=-1,survive=0;
 for(let n=start;n<end;n++){
  let x=n;const P=[];for(let j=0;j<width;j++){P.push(x%19);x=Math.floor(x/19);}
  let Q=P,t=0;for(;t<228;t++){Q=step(Q,t,rows,side);if(Q===null)break;}
  hist[t]=(hist[t]??0)+1;
  if(t>max){max=t;best.length=0;best.push(P);}else if(t===max&&best.length<3)best.push(P);
  if(t===228){survive++;if(eq(P,Q))witnesses.push(P);}
 }
 return {width,cut,side,start,end,hist,max,best,survive,witnesses};
}

const [width,cut,side,start,end]=process.argv.slice(2);
console.log(JSON.stringify(search(Number(width),Number(cut),side,Number(start??0),Number(end??19**Number(width)))));
