const ten=k=>10**k,rev=(n,u)=>Number(String(n).padStart(u,"0").split("").reverse().join("")),ck=(p,s)=>{if(!p)throw Error(s)};
const u0=3,U0=1000,id=(e,d)=>e*U0+d,decode=i=>[Math.floor(i/U0),i%U0],states=[],set=new Set();
for(let d=0;d<1000;d++){if(Math.floor(d/100)+d%10!==9)continue;let R=rev(d,3),sd=d+R;if(sd===999)continue;let j=sd>=1000?0:1;for(let eps of [-1,0,1]){let Re=R-eps;if(Re<0||Re>=1000)continue;let e=rev(Re,3),gamma=j+eps;if(gamma<0||gamma>1)continue;if(e!==d&&Math.abs(e-d)%100!==0)continue;states.push(id(e,d));set.add(id(e,d))}}
function gate(e,d){let ds=String(d).padStart(5,"0").split("").map(Number),es=String(e).padStart(5,"0").split("").map(Number),x=ds[4];if(es[4]!==x||ds[0]+x!==9||es[3]+ds[1]!==9)return null;let z=Number(ds.slice(1,4).join("")),r=[...ds.slice(1,4)].reverse(),a=[es[0]+x-r[0],es[1]+r[0]-r[1],es[2]+r[1]-r[2]];if(a.some(n=>n<0||n>9))return null;let en=Number(a.join(""));return set.has(id(en,z))?id(en,z):null}
let edges=[],stats={starts:states.length,nodes:0,at2:0,gates:0,exactEdges:0,invalid:0};
for(let i of states){let [e0,d0]=decode(i),seen=new Set();
 function go(e,d,u,growth,flat,path){stats.nodes++;if(growth===2){stats.at2++;let j=gate(e,d);if(j!==null){stats.gates++;let key=j+":"+JSON.stringify(path);if(!seen.has(key)){seen.add(key);edges.push({i,j,path:path.slice()})}}}
  if(path.length>=14)return;let U=ten(u),Rd=rev(d,u),Re=rev(e,u),sd=d+Rd;if(sd===U-1){stats.invalid++;return}let j=sd>=U?0:1,gamma=j+Rd-Re;if(gamma<0||gamma>1){stats.invalid++;return}
  let a=e+Re+gamma,beta=Math.floor(a/U),e0=a%U,d0=sd-U+(U+1)*j;
  if(flat<4)go(e0,d0,u,growth,flat+1,[...path,{e,d,u,g:0,gamma,beta,j}]);
  if(growth<2)for(let tau=0;tau<10;tau++)go(e0+tau*U,d0+9*U*j,u+1,growth+1,0,[...path,{e,d,u,g:1,gamma,beta,j,tau}]);
 }go(e0,d0,3,0,0,[])
}
stats.exactEdges=edges.length;let adj=new Map(states.map(i=>[i,[]]));for(let e of edges)adj.get(e.i).push(e);let live=new Set(states);while(true){let next=[...live].filter(i=>adj.get(i).some(e=>live.has(e.j)));if(next.length===live.size)break;live=new Set(next)}
let le=edges.filter(e=>live.has(e.i)&&live.has(e.j));let cat={};for(let e of le){let k=e.path.map(z=>z.g).join("")+"/"+e.path.map(z=>z.gamma).join("")+"/"+e.path.map(z=>z.beta).join("");cat[k]=(cat[k]??0)+1}
console.log(JSON.stringify({stats,live:[...live].map(decode),liveEdges:le.map(e=>({...e,from:decode(e.i),to:decode(e.j)})),calendars:cat}));
