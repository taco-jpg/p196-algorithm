
const leftRows = [
  [17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],
  [12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],
  [6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],
  [10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],
  [2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],
  [3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],
  [7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],
  [8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]
];
function norm(xs,c){const out=[]; for(const x of xs){out.push((x+c)%10);c=Math.floor((x+c)/10);}return[out,c];}
function low(t){const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)[1])[1];}
function high(t,j){const r=leftRows[t%8],rr=[...r].reverse();return norm(r.slice(j%20).reverse(),norm(rr.concat(rr),0)[1])[1];}
function step(t,q,a){const lo=norm(q,low(t))[0],hi=norm([...q].reverse(),a)[0].reverse();const out=q.map((_,i)=>lo[i]+(t%2===1?hi[i]:i===0?(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10:hi[i-1]));return t%4===0?out.slice(1):out;}

const live=[],bad=[];let tested=0,first=0,refined=0;
for(const [f,h] of [[0,1],[1,0],[1,1]])for(let R=0;R<=18;R++)for(let mask=0;mask<64;mask++){
 const [A,B,C,D,E,F]=Array.from({length:6},(_,i)=>(mask>>i)&1);tested++;
 const N=15+f,P=7+f,X=14+2*f+h,g=Math.floor((R+A)/10);
 const S=(R+1)%10+(N+g)%10;if(Math.floor((S+B)/10)!==h)continue;
 const U=S%10+(S+B)%10,M2=Math.floor((U+C)/10),s3=X-5;
 const V=(U+1)%10+(X+M2)%10,M3=Math.floor((V+D)/10);
 const s4=s3%10+(s3+M3)%10;
 const W=(V+1)%10+(V+D)%10,M4=Math.floor((W+E)/10);
 const x5=(s4+1)%10+(18+Math.floor((s4+M4)/10))%10;
 const Y=W%10+(s4+M4)%10,Af=Math.floor((Y+F)/10);
 first++;
 const port=s3===10&&M3===0&&s4===0&&x5===9||s3===11&&s4===2+M3&&x5===11+M3||s3===12&&s4===4+M3&&x5===13+M3;
 if(!port)continue;refined++;
 const fifthPort=(x5===9&&Af===1)||(x5===11)||(x5===12&&Af===0)||(x5===13)||(x5===14);
 if(!fifthPort)continue;
 const rows=[[17,3,6,1,10,1,N,R],[11,9,7,2,2,P,S],[3,9,15,4,4,X,U],[9,13,5,10,8,s3,V],[0,7,12,0,18,s4,W],[7,10,3,9,x5,Y]];
 const images=[0,1,2,3,4].map((t,i)=>step(t,rows[i],[A,B,C,D,E][i]));
 if(!images.every((x,i)=>JSON.stringify(x)===JSON.stringify(rows[i+1])))bad.push({f,h,R,A,B,C,D,E,F,N,P,X,S,U,s3,V,s4,W,x5,Y,images});
 const moving4bad=W===9&&E===1&&F===1;
 live.push({f,h,R,A,B,C,D,E,F,N,P,X,g,S,U,M2,s3,V,M3,s4,W,M4,x5,Y,Af,moving4bad});
}
const unique=(rs,ks)=>[...new Set(rs.map(r=>ks.map(k=>r[k]).join(",")))].map(s=>s.split(",").map(Number));
return {schema:"P196_R13_PORT_A_EARLY_DISPLAYED_DIAGNOSTIC_V1",scope:"DISPLAYED_EQUATIONS_ONLY_NOT_LEAN_OR_ACTUAL_ACCEPTANCE",tested,first,refined,live:live.length,bad,byX:[15,16,17].map(X=>({X,count:live.filter(r=>r.X===X).length,ports:unique(live.filter(r=>r.X===X),["U","V","M3","s4","W","x5","Y","Af"])})),moving4excluded:live.filter(r=>r.moving4bad).length,rows:live};
