const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}


const hits=[],stage={tested:0,first:0,mid:0,last:0};
for(let x=10;x<=13;x++) for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let d=0;d<2;d++){
 if(Math.floor((x+a)/10)!==1)continue;
 const r57=[8,9,5,11,4,x],r58=step(57,r57,a).slice(0,6),r59=step(58,r58,b).slice(0,6),r60=step(59,r59,c).slice(0,6),r61=step(60,r60,d).slice(0,5);
 for(let e=0;e<2;e++)for(let f=0;f<2;f++)for(let g=0;g<2;g++)for(let h=0;h<2;h++){
  stage.tested++;
  if(Math.floor((r61[4]+e)/10)!==1)continue;stage.first++;
  const r62=step(61,r61,e).slice(0,5),r63=step(62,r62,f).slice(0,5);
  if(Math.floor((r63[4]+g)/10)!==1)continue;stage.mid++;
  const r64=step(63,r63,g).slice(0,5),r65=step(64,r64,h).slice(0,4);
  if(r65[2]!==16||![2,3,6,7,8].includes(r65[3]))continue;stage.last++;
  hits.push({x,a,b,c,d,e,f,g,h,r58,r59,r60,r61,r62,r63,r64,r65});
 }
}
return {stage,hits};