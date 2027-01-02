const alias={"starts":[[24,1,1,1]],"edges":[[24,6,0,1,0,11],[24,20,1,1,1,11],[24,30,1,2,1,11],[24,44,2,2,2,11],[6,135,8,9,18,9],[20,0,0,0,0,0],[20,10,0,1,0,0],[20,24,1,1,1,0],[30,5,0,0,10,10],[30,15,0,1,10,10],[30,29,1,1,11,10],[30,150,9,0,9,10],[44,6,0,1,0,11],[44,20,1,1,1,11],[44,30,1,2,1,11],[44,44,2,2,2,11],[135,115,7,7,16,7],[135,129,8,7,17,7],[135,139,8,8,17,7],[135,153,9,8,18,7],[0,0,0,0,0,0],[0,10,0,1,0,0],[0,24,1,1,1,0],[10,5,0,0,10,10],[10,15,0,1,10,10],[10,29,1,1,11,10],[10,150,9,0,9,10],[5,5,0,9,9,9],[5,150,9,9,8,9],[15,15,0,0,9,9],[15,29,1,0,10,9],[29,20,1,0,0,10],[29,30,1,1,0,10],[29,44,2,1,1,10],[150,115,7,8,17,8],[150,129,8,8,18,8],[150,139,8,9,18,8],[115,115,7,7,16,7],[115,129,8,7,17,7],[115,139,8,8,17,7],[115,153,9,8,18,7],[129,9,0,9,9,8],[129,130,8,8,7,8],[129,144,9,8,8,8],[129,154,9,9,8,8],[139,135,8,8,17,18],[139,149,9,8,18,18],[139,159,9,9,18,18],[153,24,1,0,0,9],[9,20,1,0,0,10],[9,30,1,1,0,10],[9,44,2,1,1,10],[130,115,7,8,17,8],[130,129,8,8,18,8],[130,139,8,9,18,8],[144,130,8,9,8,9],[144,144,9,9,9,9],[154,9,0,0,10,9],[154,154,9,0,9,9],[149,9,0,9,9,8],[149,130,8,8,7,8],[149,144,9,8,8,8],[149,154,9,9,8,8],[159,135,8,8,17,18],[159,149,9,8,18,18],[159,159,9,9,18,18]],"R":[24,6,20,30,44,135,0,10,5,15,29,150,115,129,139,153,9,130,144,154,149,159],"live":[20,0,139,159,24,44,135,29,150,115,9,130,6,30,10,5,15,129,153,144,154,149],"endEven":[20,0,139,159],"endOdd":[24,20,44,135,0,29,150,115,139,9,130,159],"stateDecode":"fl+2fh+4gl+8gh+16lag"};
const G=[0,0,0,1,0,1,0,1],T=8,full=255,sh=G.map((g,j)=>g?G.slice(0,j).reduce((a,b)=>a+b,0):-1),pw=[1,10,100],cap=40000,productCap=100000;
const W=Array.from({length:4},()=>Array.from({length:19},()=>[]));for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let q=0;q<19;q++)for(let L=0;L<2;L++)for(let H=0;H<2;H++){if(((q+l)/10|0)!==L||((q+H)/10|0)!==h)continue;W[2*l+h][q].push({next:2*L+H,lo:(q+l)%10,hi:(q+H)%10})}
const ck=(x,s)=>{if(!x)throw Error(s)},ae=Array.from({length:160},()=>[]);for(let e of alias.edges)ae[e[0]].push(e);
function chain(cut,ph,q,ms,cb){function go(j,x,nCut,nPh,mask){if(x<0||x>18)return;if(j===T){cb(nCut,nPh,x,mask);return}
let k=(cut>>>(2*j))&3,g=G[j],h=g?Math.floor(ph/pw[sh[j]])%10:0;for(let e of W[k][x]){let a=g?h:e.hi,b=e.lo;go(j+1,a+b,nCut|(e.next<<(2*j)),nPh+(g?e.hi*pw[sh[j]]:0),mask|(a!==b?1<<j:0))}}go(0,q,0,0,ms)}
let uniformCut=0,uniformPh=0,x=2;for(let j=0;j<T;j++){let c=x>=10?1:0,a=(x+c)%10;uniformCut|=(3*c)<<(2*j);if(G[j])uniformPh+=a*pw[sh[j]];x=2*a}ck(x===8,"scalar final");
const initCut=G.reduce((a,g,j)=>a|(g<<(2*j)),0),initPh=111;
function term(s){let [fl,fh,gl,gh,lag]=[s.a&1,s.a>>1&1,s.a>>2&1,s.a>>3&1,s.a>>4],out=[];
 for(let c0=0;c0<10;c0++){let cf=c0+10*fh-fl;if(cf<0||cf>18||cf%2)continue;for(let k=0;k<2;k++){let q=lag+10*k-gl;if(q<0||q>18||q!==c0+10*gh-k)continue;
  function go(j,extra,c,mask){if(j===T){ck(c===-1&&extra.length===2,"terminal geometry");out.push({labels:extra,mask,c0:2*c0,cF:cf,extraN:q});return}
   let cut=(s.cut>>>(2*j))&3,g=G[j],prev=g?Math.floor(s.ph/pw[sh[j]])%10:0;
   function row(i,k,last,outQ,ms){
    if(i===extra.length){let l=k>>1,h=k&1;if(c<0){if(l!==h)return;go(j+1,outQ,g?2*last:-1,ms);return}
       if(((c+l)/10|0)!==h)return;let z=(c+l)%10;if(g)go(j+1,[...outQ,last+z],-1,ms|(last!==z?1<<j:0));else go(j+1,outQ,2*z,ms);return}
    for(let e of W[k][extra[i]]){let a=g?last:e.hi,b=e.lo;row(i+1,e.next,e.hi,[...outQ,a+b],ms|(a!==b?1<<j:0))}
   }row(0,cut,prev,[],mask)
  }go(0,[],2*c0,s.ms)
 }}return out
}
// Safety in fixed isolated ascent inside arbitrary anti tape: scalar strict flanks.
function interiorMask(){let q=[...Array(20).fill(2),1,...Array(20).fill(2)],base=2,mask=0;for(let t=0;t<T;t++){let g=G[t],m=q.length,c=base>=10?1:0,l=[c],h=Array(m+1);h[m]=c;for(let x of q)l.push((x+l.at(-1))/10|0);for(let i=m-1;i>=0;i--)h[i]=(q[i]+h[i+1])/10|0;let lo=q.map((x,i)=>(x+l[i])%10),hi=q.map((x,i)=>(x+h[i+1])%10),d=(base+c)%10,arr=lo.map((x,i)=>{let a=g?(i?hi[i-1]:d):hi[i];if(a!==x)mask|=1<<t;return a+x});q=arr;base=2*d}return mask}
let im=interiorMask();
function graph(side){let st=[],ids=new Map(),edges=[],accept=[],starts=[],terminals=[],hitcap=false,ec=0;
 function get(a,cut,ph,ms){let key=a+":"+cut+":"+ph+":"+ms;if(ids.has(key))return ids.get(key);if(st.length>=cap){hitcap=true;throw Error("graph cap")}let i=st.length;ids.set(key,i);st.push({a,cut,ph,ms});edges.push([]);return i}
 try{
 if(side==="head"){get(-1,0,0,0);chain(initCut,initPh,2,0,(cnt,ph,z,ms)=>{edges[0].push({j:get(24,cnt,ph,ms),z,input:2,alias:null});ec++})}
 else starts.push(get(29,uniformCut,uniformPh,0));
 for(let i=side==="head"?1:0;i<st.length;i++){let s=st[i];
  if(side==="head"&&s.a===24&&s.cut===uniformCut&&s.ph===uniformPh)accept.push(i);
  if(side==="tail"){for(let a of term(s))terminals.push({i,...a})}
  for(let e of ae[s.a]){let q=e[2]+e[3];chain(s.cut,s.ph,q,s.ms,(cnt,ph,z,ms)=>{edges[i].push({j:get(e[1],cnt,ph,ms),z,input:q,alias:e});ec++})}
 }
 }catch(e){if(!hitcap)throw e}
 return {st,edges,accept,starts,terminals,hitcap,ec}
}
let H=graph("head");console.log(JSON.stringify({head:H.st.length,edges:H.ec,accept:H.accept.length,cap:H.hitcap,interiorMask:im,uniformCut,uniformPh}));
let B=graph("tail");console.log(JSON.stringify({tail:B.st.length,edges:B.ec,ends:B.terminals.length,cap:B.hitcap}));
let tailN=B.st.length,te=B.edges.slice(),final=[];
for(let a of B.terminals){let p=te.length;te.push([{j:p+1,z:a.labels[1],extra:true}]);te.push([]);te[a.i].push({j:p,z:a.labels[0],extra:true});final.push({i:p+1,...a})}
let pre=te.map(()=>[]);for(let i=0;i<te.length;i++)for(let e of te[i])pre[e.j].push({i,e});
let Q4=new Map([[0,[]]]);for(let t=0;t<3;t++){let Q=new Map();for(let [i,path] of Q4)for(let e of te[i])if(e.z===8&&!Q.has(e.j))Q.set(e.j,[...path,{i,e}]);Q4=Q}
let acc=new Set(H.accept),seen=new Map(),Q=[],par=[],pcap=false,match=null;
function get(i,j,mask,p,he,be,term){let key=i+":"+j+":"+mask;if(seen.has(key))return;if(Q.length>=productCap){pcap=true;throw Error("product cap")}seen.set(key,Q.length);Q.push({i,j,mask});par.push({p,he,be,term})}
try{for(let t of final)get(0,t.i,t.mask,-1,null,null,t);for(let u=0;u<Q.length;u++){let s=Q[u];if(acc.has(s.i)&&Q4.has(s.j)&&((H.st[s.i].ms|s.mask|im)===full)){match=u;break}for(let a of H.edges[s.i])for(let b of pre[s.j])if(a.z===b.e.z)get(a.j,b.i,s.mask,u,a,b.e,null)}}catch(e){if(!pcap)throw e}
let witness=null;if(match!==null){let x=match,hp=[],bp=[],end=Q[match];while(par[x].p>=0){hp.push(par[x].he);bp.push(par[x].be);x=par[x].p}hp.reverse();let tail=[...Q4.get(end.j).map(z=>z.e),...bp],term=par[x].term;witness={head:hp,tail,term,headMask:H.st[end.i].ms,tailMask:end.mask}}
console.log(JSON.stringify({product:Q.length,productCap:pcap,Q4:Q4.size,witness,unknown:H.hitcap||B.hitcap||pcap,headCap:H.hitcap,tailCap:B.hitcap}));
