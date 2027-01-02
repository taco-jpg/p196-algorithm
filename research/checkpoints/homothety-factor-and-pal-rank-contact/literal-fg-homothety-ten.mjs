console.log(JSON.stringify((()=>{
const rev=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+rev(n),pow=r=>10n**BigInt(r);
const C=1135046n,D=5729735n,checks=[];
for(const r of [7,8,9,10,20,51,100,501]){let Q=pow(r),b=C*(Q-1n),x=f(b),y=f(x),z=f(y);if(x!==D*(Q-1n)||y!==10n*b||z!==15945149n*(Q-1n)||[b,x,y].some(n=>n===rev(n))||String(x).length!==String(b).length||String(y).length!==String(x).length+1)throw Error('literal '+r);checks.push([r,String(b).length,String(x).length,String(y).length])}
const ss=[],ids=new Map(),es=[],ts=[];function add(s){let k=s.join(',');if(!ids.has(k)){ids.set(k,ss.length);ss.push(s)}return ids.get(k)}
function tr(s,x){let[l,h,a,b,p,y]=s,q=x+y,d=(q+l)%10,L=Math.floor((q+l)/10),o=[];for(let H=0;H<=1;H++){let D=q+H-10*h;if(D<0||D>9)continue;let r=d+D,A=Math.floor((r+a)/10);if((r+a)%10!==p)continue;for(let B=0;B<=1;B++){let Y=r+B-10*b;if(Y>=0&&Y<=9)o.push([L,H,A,B,x,Y])}}return o}
const first=tr([0,0,0,1,0,1],4).map(add);
for(let i=0;i<ss.length;i++){let[l,h,a,b,p,y]=ss[i],d=(2*y+l)%10,even=l===h&&a===b&&p===y,odd=Math.floor((2*y+l)/10)===h&&(2*d+a)%10===p&&Math.floor((2*d+a)/10)===b;if(even||odd)ts.push([i,even,odd]);for(let x=0;x<=9;x++)for(let s of tr(ss[i],x))es.push([i,add(s),x,y])}
const live=new Set(ts.map(t=>t[0]));for(let n=0;n<ss.length;n++)for(let[i,j]of es)if(live.has(j))live.add(i);
let sec=es.filter(e=>first.includes(e[0])&&live.has(e[1]));
if(ss.length!==42||es.length!==50||ts.length!==6||live.size!==20||JSON.stringify(sec)!=='[[1,4,5,1]]')throw Error('graph');
return {checks,states:ss.length,edges:es.length,terminals:ts,live:live.size,first,liveFirst:first.filter(i=>live.has(i)),liveSecond:sec};})(),null,2));
