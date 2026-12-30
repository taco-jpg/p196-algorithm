const leftRows=[[17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],[12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],[6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],[10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],[2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],[3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],[7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],[8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]];

function norm(q,c){const d=[];for(const x of q){d.push((x+c)%10);c=Math.floor((x+c)/10);}return [d,c];}
function low(t){const r=leftRows[t%8],c=norm(r.concat(r),0)[1];return norm(r.slice(0,Math.floor((t+3)/4)%20),c)[1];}
function high(t,j){const r=leftRows[t%8],rev=r.slice().reverse(),c=norm(rev.concat(rev),0)[1];return norm(r.slice(j%20).reverse(),c)[1];}
function step(t,q,inward){const lo=norm(q,low(t))[0],hi=norm(q.slice().reverse(),inward)[0].reverse();const z=q.map((x,i)=>lo[i]+(t%2?hi[i]:i?hi[i-1]:(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10));return t%4?z:z.slice(1);}
function hcut(q,k,c){return norm(q.slice(k).reverse(),c)[1];}


const records=[];
for(let mask=0;mask<64;mask++){
  const [b,c,d,e,f,g]=Array.from({length:6},(_,i)=>(mask>>i)&1);
  const q73=[11,12,16,18],q74=step(73,q73,1),q75=step(74,q74,b),q76=step(75,q75,c),
    q77=step(76,q76,d),q78=step(77,q77,e),q79=step(78,q78,f),q80=step(79,q79,g);
  const gate=Math.floor((q75[2]+Math.floor((q75[3]+c)/10))/10)===1&&q78[0]===7&&q80[0]===17&&[3,12].includes(q80[1])&&[1,6,10,15].includes(q80[2]);
  if(gate)records.push({bits:{a:1,b,c,d,e,f,g},rows:[q73,q74,q75,q76,q77,q78,q79,q80],
    low75cut4:norm(q75,low(75))[1],low76cut4:norm(q76,low(76))[1],low77cut3:norm(q77,low(77))[1],
    prev76:q76[3]});
}
return {scope:"NEW_FIXED_ACCEPTED_73_SIXTEEN_RESIDUAL_ONLY",cases:64,accepted_entry:{fourth73:18,cut73four:1},records};