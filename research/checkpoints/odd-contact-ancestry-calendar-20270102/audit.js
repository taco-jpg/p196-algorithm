// Exact packet certificate and independent original integer controls.
console.log((()=>{
const assert=(p,m)=>{if(!p)throw Error(m)};
const P=[1,5,0,13,0,16,15,2,17,14,12,1,14,15,8,3,2,9,8,12,4,18,4,14,16,2,9,14,12,16,5,9,1,18,12], C=[16,12,4,9,5,9,9,11,16,7,18,18,17,15,6,11,9,10,5,8,8,5,11,13,3,9,13,11], T=[16,12,9,8,15,11];
function init(cal){return [...cal].map(g=>g==='G'?11:0)}
function next(cal,states,qs,target){const out=new Map();
function rec(s,i,q,v,mid){if(i===s.length){if(q===target)out.set(v.join(',')+'|'+mid,{s:v,mid});return;}
let l=Math.floor(s[i]/20),h=Math.floor(s[i]/10)%2,z=s[i]%10,g=cal[i]==='G';
for(let H=0;H<=1;H++)if(Math.floor((q+H)/10)===h){let d=(q+l)%10,e=(q+H)%10,y=g?z+d:d+e;rec(s,i+1,y,[...v,20*Math.floor((q+l)/10)+10*H+(g?e:0)],i===2?y===18:mid);}}
for(const a of states)for(const q of qs)rec(a.s,0,q,[],false);return [...out.values()];}
function run(cal,state,word,offset){let a=[{s:state,mid:false}];for(let i=0;i<word.length;i++)a=next(cal,a,[word[i]],[8,10,4][offset+i]??9);return a;}
const cal='FFFGFFFFG',loop=[30,10,20,30,10,0,10,30,13],terminal=[30,0,0,39,30,30,30,10,13],eq=(a,b)=>a.join(',')===b.join(',');
assert(run(cal,init(cal),P,0).some(a=>eq(a.s,loop)&&!a.mid),'prefix');
assert(run(cal,loop,C,P.length).some(a=>eq(a.s,loop)&&!a.mid),'loop');
assert(run(cal,loop,T,P.length).some(a=>eq(a.s,terminal)&&a.mid),'suffix');
const l=s=>Math.floor(s/20),h=s=>Math.floor(s/10)%2,z=s=>s%10;
for(let i=0;i<3;i++)assert(l(terminal[i])===h(terminal[i]),'even flat center');
assert(l(terminal[3])===h(terminal[3])&&z(terminal[3])===9,'even growth center');
for(let i=4;i<=6;i++)assert(l(terminal[i])===1&&h(terminal[i])===1,'center 9 flat');
assert(l(terminal[7])===0&&h(terminal[7])===1,'center 8 contact');
assert(h(terminal[8])===1&&z(terminal[8])+6+l(terminal[8])===9,'odd growth extra pair');
const counts=[];
for(let k=1;k<=3;k++){const c='G'+'F'.repeat(k)+'GFFFFG';let a=[{s:init(c),mid:false}],row=[];
for(let t=0;t<4;t++){a=next(c,a,Array.from({length:t?19:18},(_,i)=>i+(t?0:1)),[8,10,4,9][t]);row.push(new Set(a.map(b=>b.s.join(','))).size);if(!a.length)break;}
assert(row.join(',')===[[8,4,16,0],[8,32,0],[8,48,8,0]][k-1].join(','),'calendar exclusion');counts.push(row);}
function rev(s){return [...s].reverse().join('')}
function stock(s){let i=Math.floor((s.length-1)/2),j=Math.floor(s.length/2);while(i>=0&&j<s.length&&s[i]==='9'&&s[j]==='9'){i--;j++;}return Math.max(0,j-i-1);}
let clocks=0;
for(let j=0;j<=80;j++){const q=P.concat(...Array.from({length:j},()=>C),T),r=q.length-2;
let s=q.map(x=>Math.min(9,x)).join('')+q.slice().reverse().map(x=>Math.max(0,x-9)).join('');
const widths='FFFGFFFFGF',ss=[0,0,0,2,1,1,1,1,0,0,2*r],mismatch=[0,2,0,2,0,2,1,1,0,0,0];
for(let t=0;t<=10;t++){assert(stock(s)===ss[t],'stock '+j+' '+t);assert([...s].findIndex((x,i)=>x!==s[s.length-1-i])===mismatch[t],'mismatch');if(t<10){const v=(BigInt(s)+BigInt(rev(s))).toString();assert(v.length-s.length===Number(widths[t]==='G'),'width');s=v;clocks++;}}
assert(s==='904'+'9'.repeat(2*r)+'508','literal target');}
return {clocks,counts,rank:'39+28j',loop,terminal};
})());
