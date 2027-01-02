/* Exact selected true-center emissions and depletion; no recurrence claim. */
const cap=[[17,5,0,1,13,4,14,12,9,8,15,16,17,13,17,9,1,4,4,11,8,16,0,9,14,11,9,11,6,13,18,9,4,7,17,15,9,7],[17,6,11,2,10,16,18,16,5,17,10,8,12,6,5,16,2,11,16,13,1,11,16,0,9,14,4,4,17,1,7,18,9,4,12,9,12,15],[17,8,17,8,6,17,13,14,6,8,0,0,4,0,4,5,9,10,9,2,11,6,18,15,0,9,18,17,4,9,18,12,18,8,15,6,7,9],[17,13,14,14,10,10,6,0,4,9,17,0,8,8,9,9,10,1,1,4,9,17,11,11,14,0,18,15,6,9,18,5,6,16,10,6,8,14]],tile=[[13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7],[4,6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15],[1,2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18],[1,7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5]],rows=[[{"w":[7,3,5,3,6,11,7,4,8,3,1,4,8,2,5,3,9,1,2,0,7,3,5,3],"c":7,"odd":true,"pre":0,"l":0,"a":0,"t":1,"k":0,"stk":0},{"w":[6,0,8,7,9,2,6,4,6,3,10,2,5,1,6,8,5,1,7,4,6,0,8,8,1],"c":99,"odd":false,"pre":4,"l":1,"a":0,"t":2,"k":1,"stk":3},{"w":[1,4,8,2,5,3,9,1,2,0,7,3,5,3,6,11,7,4,8,3,1,4,8,3,11],"c":6,"odd":true,"pre":3,"l":1,"a":0,"t":3,"k":1,"stk":2},{"w":[10,2,5,1,6,8,5,1,7,4,6,0,8,7,9,2,6,4,6,3,10,2,5,3,6,4],"c":99,"odd":false,"pre":3,"l":1,"a":0,"t":0,"k":2,"stk":1},{"w":[7,3,5,3,6,11,7,4,8,3,1,4,8,2,5,3,9,1,2,0,7,3,5,8,11,0],"c":9,"odd":true,"pre":0,"l":0,"a":0,"t":1,"k":2,"stk":0}],[{"w":[2,6,4,6,3,10,2,5,1,6,8,5,1,7,4,6,0,8,7,9,2,6,4,6],"c":2,"odd":true,"pre":9,"l":1,"a":1,"t":1,"k":2,"stk":0},{"w":[3,9,1,2,0,7,3,5,3,6,11,7,4,8,3,1,4,8,2,5,3,9,1,1,8],"c":99,"odd":false,"pre":5,"l":0,"a":1,"t":2,"k":3,"stk":3},{"w":[8,5,1,7,4,6,0,8,7,9,2,6,4,6,3,10,2,5,1,6,8,5,1,6,10],"c":3,"odd":true,"pre":6,"l":0,"a":1,"t":3,"k":3,"stk":2},{"w":[11,7,4,8,3,1,4,8,2,5,3,9,1,2,0,7,3,5,3,6,11,7,4,6,3,5],"c":99,"odd":false,"pre":6,"l":0,"a":1,"t":0,"k":0,"stk":1},{"w":[2,6,4,6,3,10,2,5,1,6,8,5,1,7,4,6,0,8,7,9,2,6,4,1,10,9],"c":0,"odd":true,"pre":9,"l":1,"a":1,"t":1,"k":0,"stk":0}]];
const alph=Array.from({length:10},(_,i)=>[i,i]).concat([[0,9],[9,0]]);
const code=a=>alph.findIndex(x=>JSON.stringify(x)===JSON.stringify(a));
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const req=(p,s)=>{if(!p)throw Error(s)};
const mod=(n,m)=>(n%m+m)%m;
function calc(pre,tail,odd,c,cl,ca){let low=[],high=[],center=null,outC=null,carry=cl;
 function emit(q){let v=q+carry;carry=Math.floor(v/10);return v%10}
 for(let i=0;i<tail.length;i++)low.push(emit(tail[i][0]+(i===0?pre:tail[i-1])[0]));
 let last=tail.at(-1);
 if(!odd)center=emit(last[0]+last[1]);else {low.push(emit(last[0]+c));high.push(emit(last[1]+c))}
 for(let i=tail.length-1;i>=0;i--)high.push(emit(tail[i][1]+(i===0?pre:tail[i-1])[1]));
 high.reverse();let q=low.map((d,i)=>d+high[i]);carry=ca;let a=q.map(v=>{emit(v);return carry});
 if(!odd){emit(2*center);outC=2*center-9*carry}
 let b=q.slice().reverse().map(v=>{emit(v);return carry}).reverse();
 return {tail:q.map((v,i)=>[v-9*b[i],v-9*a[i]]),c:outC,q}
}
const body=[[5,4,4,5],[0,10,9,11],[1,1,8,8],[11,6,10,3]];
function stock(s){let n=0;for(let i=s.w.length-1;i>=0&&s.w[i]===body[s.t][mod(s.k-s.w.length+i,4)];i--)n++;return n}
function norm(q,rev=false){let idx=[...q.keys()];if(rev)idx.reverse();let c=0,inp=[],ds=[],out=[];for(let i of idx)c=Math.floor((q[i]+c)/10);let init=c;for(let i of idx){inp[i]=c;ds[i]=(q[i]+c)%10;c=Math.floor((q[i]+c)/10);out[i]=c}req(c===init,"cyclic ports");return {inp,ds,out}}
const max9=w=>{let n=0,k=0;for(let v of w.concat(w)){k=v===9?k+1:0;n=Math.max(n,k)}return n};
const red=tile.map(w=>{let q=w.map(x=>18-x),L=norm(q),H=norm(q,true);return q.map((x,i)=>code([x-9*H.out[i],x-9*L.out[i]]))});
const outPorts=red.map(w=>{let p=w.map(i=>alph[i]),l=p.map((x,i)=>x[0]+p[mod(i-1,20)][0]),h=p.map((x,i)=>x[1]+p[mod(i-1,20)][1]),L=norm(l),H=norm(h,true),q=L.ds.map((x,i)=>x+H.ds[i]),A=norm(q),B=norm(q,true);req([l,h,q].every(v=>max9(v)<=1),"strict reset");return {l:L.inp,a:A.inp,next:q.map((x,i)=>code([x-9*B.out[i],x-9*A.out[i]]))}});
for(let t=0;t<4;t++)req(same(outPorts[t].next,red[(t+1)%4]),"reduced p20 cycle");
let inverses=[0,0];
for(let p=0;p<2;p++)for(let pre=0;pre<12;pre++)for(let x=0;x<12;x++)for(let y=0;y<12;y++)for(let l=0;l<2;l++)for(let a=0;a<2;a++){
 let z=calc(alph[pre],[alph[x],alph[y]],false,0,l,a);if(z.c!==(p===0?6:3)||!same(z.tail.map(code),p===0?[3,11]:[6,10]))continue;
 inverses[p]++;req(same([pre,x,y,l],p===0?[8,8,1,0]:[1,1,8,1]),"E/H rigidity");
}
req(same(inverses,[2,2]),"E/H inverse total");
for(let side=0;side<2;side++){let op=side===0?1:0,end=side===0?1:16,start=end-23;
 req(same(rows[side][0].w,Array.from({length:24},(_,i)=>red[op][mod(start+i,20)])),"source tile");
 for(let t=0;t<4;t++){let s=rows[side][t],u=rows[side][t+1],p=(op+t)%4;
 req(s.pre===red[p][mod(start-1,20)]&&s.l===outPorts[p].l[mod(start,20)]&&s.a===outPorts[p].a[mod(start,20)],"actual periodic inlets");
 let z=calc(alph[s.pre],s.w.map(i=>alph[i]),s.odd,s.c,s.l,s.a);
 req(same(z.tail.map(code),u.w)&&(z.c??99)===u.c,"exact true center step");
 req(stock(s)===s.stk&&stock(u)===u.stk,"center stock");
 }
 for(let l=0;l<2;l++)for(let a=0;a<2;a++){let s=rows[side][4],z=calc(alph[s.w.at(-3)],s.w.slice(-2).map(i=>alph[i]),true,s.c,l,a);req(code(z.tail.at(-1))===(side===0?0:9),"failed immediate reemit");}
}
const step=n=>n+BigInt(String(n).split("").reverse().join(""));
function redW(w){let d=[...String(w)].map(Number),a=d.slice(1,-1).map(x=>9-x).reverse(),q=a.map((v,i)=>v+a[a.length-1-i]),carry=0,out=q.map(v=>{carry=Math.floor((v+carry)/10);return carry}),res=q.map((v,i)=>v-9*out[q.length-1-i]);return {codes:res.slice(0,Math.floor(res.length/2)).map((x,i)=>code([x,res[res.length-1-i]])),center:res.length%2?res[Math.floor(res.length/2)]:99}}
let controls=0;
for(let side=0;side<2;side++)for(let k of [2,3]){
 let op=side===0?1:0,end=side===0?1:16,c=side===0?1:8,row=cap[op].concat(Array.from({length:k},()=>tile[op]).flat(),tile[op].slice(0,end+1));
 let n=BigInt(row.map(x=>Math.min(9,x)).join("")+c+row.slice().reverse().map(x=>Math.max(0,x-9)).join(""));let width=String(n).length;
 for(let t=0;t<=4;t++){let d=String(n),q=[...d].map((v,i)=>Number(v)+Number(d[d.length-1-i])),r=redW(n),s=rows[side][t];req(d.length===width+t&&d[0]==="9"&&d.at(-1)==="8","actual W width/head");req(same(q.slice(0,38),cap[(op+t)%4]),"retained cap");req(same(r.codes.slice(-s.w.length),s.w)&&r.center===s.c,"literal whole terminal");req(d!==[...d].reverse().join(""),"nonpal");if(t===4)break;let y=step(n),ys=String(y),v=step(y);req(ys.length===d.length+1&&String(v).length===ys.length&&ys!==[...ys].reverse().join(""),"actual G F");n=v;}
 controls++;
}
console.log(JSON.stringify({controls,inverses,stock:[0,3,2,1,0],immediateReturn:false,actualGF:4,scope:"two center contacts"}));
