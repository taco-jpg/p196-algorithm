
// Exact ICE quotient synthesis for original folded DFA checker.
// A1 supplied as verified transition/mask packet. Core and residue are color
// constraints, but all actual Bad and Closed conditions independently checked.
function core(A){
 const step=(s,x)=>{let k=Math.floor(s/99),m=Math.floor(s%99/11),z=s%11;return A.transitions[k][x]*99+((m+x)%9)*11+(x-z+22)%11}
 const final=s=>{let k=Math.floor(s/99),m=Math.floor(s%99/11),z=s%11,mask=0;for(let c=0;c<11;c++){let a=c?c-1:0;if((A.accept_masks[k]>>c&1)&&((m+a)%9)%3&&(!c||z===a%11))mask|=1<<c}return mask}
 return {start:A.start*99,step,final,run:q=>q.reduce(step,A.start*99)}
}
function key(w){return w[0].join(",")+":"+w[1]}
function slot(c){return c===null?0:1+c/2}
function raw(w){let [q,c]=w;return [...q,...(c===null?[]:[c]),...q.slice().reverse()]}
function next(w){let a=raw(w),d=[],c=0;for(let x of a){let u=x+c;d.push(u%10);c=Math.floor(u/10)}if(c)d.push(c);let n=d.length,m=Math.floor(n/2),q=d.slice(0,m).map((x,i)=>x+d[n-1-i]);return [q,n%2?2*d[m]:null]}
function bad(w){let [q,c]=w;return (q.every(x=>x<=9)&&(c===null||c<=8))||(q[0]===11&&q.every(x=>x===0||x===11)&&(c===null||c===0))}
function orbit(n){let w=[[7],18],a=[];for(let t=0;t<=n;t++){a.push(w);w=next(w)}return a}
function doom(w,H=128){for(let h=0;h<=H;h++){if(bad(w))return h;w=next(w)}return -1}
function initData(A,ages=250){
 let C=core(A),pos=orbit(ages).slice(2),neg=[],tested=0,Q=[];
 function visit(k){if(!k){for(let c of [null,0,2,4,6,8,10,12,14,16,18]){if(!(C.final(C.run(Q))>>slot(c)&1))continue;tested++;let w=[Q.slice(),c];if(doom(w,64)>=0)neg.push(w)}return}for(let x=Q.length?0:1;x<19;x++){Q.push(x);visit(k-1);Q.pop()}}
 for(let k=1;k<=3;k++)visit(k);if(pos.some(w=>!(C.final(C.run(w[0]))>>slot(w[1])&1)))throw Error("actual core reject");return {pos,neg,imp:[],info:{tested,neg:neg.length}}
}
function accept(D,w,F=D.F){let s=w[0].reduce((s,x)=>D.T[s][x],D.start);return !!(F[s]>>slot(w[1])&1)}
function learn(A,data,opts={}){
 let C=core(A),color=[],T=[],P=[],N=[],parent=[],sz=[],imp=[],begin=Date.now();
 function node(c){let x=color.length;color.push(c);T.push(Array(19).fill(-1));P.push(0);N.push(2047^C.final(c));parent.push(x);sz.push(1);return x}
 let root=node(C.start),wordMap=new Map;
 function read(w){let k=key(w),v=wordMap.get(k);if(v!==undefined)return v;let s=root;for(let x of w[0]){if(T[s][x]<0)T[s][x]=node(C.step(color[s],x));s=T[s][x]}v=[s,1<<slot(w[1])];wordMap.set(k,v);return v}
 for(let w of data.pos){let [s,b]=read(w);P[s]|=b}for(let w of data.neg){let [s,b]=read(w);N[s]|=b}
 for(let [w,v]of data.imp){let [s,b]=read(w),[t,c]=read(v);imp.push([s,b,t,c])}
 let n0=color.length,nmerge=0,ntry=0,nconf=0,L=[],steps=0;
 function find(x){while(parent[x]!==x)x=parent[x];return x}
 function set(a,i,v){if(a[i]!==v){L.push([a,i,a[i]]);a[i]=v}}
 function rollback(){for(let i=L.length-1;i>=0;i--){let [a,k,v]=L[i];a[k]=v}L.length=0}
 function horn(){let change=true;while(change){change=false;for(let [s,b,t,c]of imp){s=find(s);t=find(t);if((P[s]&b)&&!(P[t]&c)){if(N[t]&c)return false;set(P,t,P[t]|c);change=true}if((N[t]&c)&&!(N[s]&b)){if(P[s]&b)return false;set(N,s,N[s]|b);change=true}}}return true}
 if(P.some((x,i)=>x&N[i])||!horn())return {inconsistent:true,pta:n0};L=[];
 function merge(a,b,commit=false){ntry++;let Q=[[a,b]],cnt=0;for(let j=0;j<Q.length;j++){let [u,v]=Q[j];u=find(u);v=find(v);if(u===v)continue;if(color[u]!==color[v]||((P[u]|P[v])&(N[u]|N[v]))){rollback();nconf++;return -1}if(sz[u]<sz[v])[u,v]=[v,u];set(parent,v,u);set(sz,u,sz[u]+sz[v]);set(P,u,P[u]|P[v]);set(N,u,N[u]|N[v]);cnt++;for(let x=0;x<19;x++){let a=T[u][x],b=T[v][x];if(b>=0){if(a<0)set(T[u],x,b);else Q.push([a,b])}}}
 if(!horn()){rollback();nconf++;return -1}if(commit){nmerge+=cnt;L.length=0}else rollback();return cnt}
 let red=[root];for(;;){if((steps++&127)===0&&Date.now()-begin>(opts.timeMs||30000))return {capped:true,pta:n0,steps,nmerge,ntry,nconf,red:red.length};
 red=[...new Set(red.map(find))];let R=new Set(red),rd=new Map;for(let r of red){let c=color[r],a=rd.get(c);if(!a)rd.set(c,a=[]);a.push(r)}let b=Infinity;for(let r of red)for(let t of T[r])if(t>=0){t=find(t);if(!R.has(t)&&t<b)b=t}if(b===Infinity)break;
 let best=-1,score=-1;for(let r of rd.get(color[b])||[]){let k=merge(r,b);if(k>score){best=r;score=k}if(k>=50)break}if(best>=0)merge(best,b,true);else red.push(b)}
 // Exact finite union of early literal age0/1; all other accepting words lie
 // in learned skeleton's A1+residue terminal masks, plus learned exclusions.
 let defaults=new Map,priority=new Map;for(let a of red){a=find(a);let c=color[a],score=10000*P[a].toString(2).replaceAll('0','').length+100*T[a].filter(x=>x>=0).length+Math.min(sz[a],99);if(!priority.has(c)||score>priority.get(c)){priority.set(c,score);defaults.set(c,a)}}
 let ids=new Map,st=[],rows=[],masks=[],allow=[];
 function get(a,e){let k=a+":"+e,idx=ids.get(k);if(idx===undefined){idx=st.length;ids.set(k,idx);st.push([a,e])}return idx}
 get(find(root),0);for(let z=0;z<st.length;z++){let [a,e]=st[z],row=[];for(let x=0;x<19;x++){let v=a<0?-1:T[find(a)][x];if(a>=0&&v<0&&opts.completeMissing)v=defaults.get(C.step(color[find(a)],x))??-1;let e1=e===0&&x===7?1:e===0&&x===15?2:3;row.push(get(v<0?-1:find(v),e1))}let f=e===1?1<<10:e===2?1<<9:0;rows.push(row);masks.push((a<0?0:P[find(a)])|f);allow.push((a<0?0:(2047^N[find(a)]))|f)}
 let cls=masks.map((m,i)=>m*2048+allow[i]);for(;;){let map=new Map,next=rows.map((r,i)=>{let k=masks[i]+":"+allow[i]+":"+r.map(v=>cls[v]).join(",");if(!map.has(k))map.set(k,map.size);return map.get(k)});let done=next.every((v,i)=>v===cls[i]);cls=next;if(done)break}
 let map=new Map,rep=[];for(let i=0;i<cls.length;i++)if(!map.has(cls[i])){map.set(cls[i],rep.length);rep.push(i)}
 let D={start:map.get(cls[0]),T:rep.map(i=>rows[i].map(v=>map.get(cls[v]))),F:rep.map(i=>masks[i]),A:rep.map(i=>allow[i])};
 if(data.pos.some(w=>!accept(D,w))||data.neg.some(w=>accept(D,w))||data.imp.some(([u,v])=>accept(D,u)&&!accept(D,v)))throw Error("ICE consistency failure");
 return {D,pta:n0,red:red.length,unmin:rows.length,states:D.T.length,nmerge,ntry,nconf,steps,ms:Date.now()-begin}
}
function physical(){
 let P=[];for(let g=0;g<=1;g++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)for(let d of g?Array.from({length:10},(_,i)=>i):[-1])P.push([g,l,h,d,1]);P.push([0,0,0,-1,0],[1,0,1,1,0]);let id=new Map(P.map((x,i)=>[x.join(),i])),T=P.map(()=>[]),F=P.map(()=>[]);
 for(let i=0;i<P.length;i++){let [g,l,h,d,k]=P[i];for(let x=0;x<19;x++)for(let b=0;b<2;b++){if((!k&&!x)||Math.floor((x+b)/10)!==h)continue;let r=[g,Math.floor((x+l)/10),b,g?(x+b)%10:-1,1],y=(x+l)%10+(g?d:(x+b)%10);T[i].push([id.get(r.join()),x,y])}
 for(let c of [null,0,2,4,6,8,10,12,14,16,18]){if(!k&&!(c>0))continue;if((c===null?l:Math.floor((c+l)/10))!==h)continue;let extra=g&&c!==null?(c+l)%10+d:null,oc=g?(c===null?2*d:null):(c===null?null:2*((c+l)%10));F[i].push([c,extra,oc])}}
 return {P,T,F,starts:[44,45]}
}
function safety(D){
 let q=[[D.start,0,false]],seen=new Map([[D.start+":0:false",0]]),prev=[-1],letter=[-1],B=new Map;
 let bf=(b,c)=>b===0?c!==null&&c>0&&c<=8:b===1?c===null||c<=8:b===2?c===null||c===0:false;
 let bs=(b,x)=>b===0?(x===0?3:x<=9?1:x===11?2:3):b===1?(x<=9?1:3):b===2?(x===0||x===11?2:3):3;
 for(let z=0;z<q.length;z++){let [s,b,started]=q[z];for(let c of [null,0,2,4,6,8,10,12,14,16,18])if((started||c>0)&&bf(b,c)){let u=11*s+slot(c);if(!B.has(u))B.set(u,[z,c])}for(let x=started?0:1;x<19;x++){let t=D.T[s][x],a=bs(b,x),k=t+":"+a+":true";if(!seen.has(k)){seen.set(k,q.length);q.push([t,a,true]);prev.push(z);letter.push(x)}}}
 function word(u){let [z,c]=B.get(u),a=[];while(prev[z]>=0){a.push(letter[z]);z=prev[z]}a.reverse();return [a,c]}
 return {pass:[...B.keys()].every(u=>!(D.F[Math.floor(u/11)]>>(u%11)&1)),nodes:q.length,B,word}
}
function exactCheck(D,{cap=200000,batch=128,timeMs=20000}={}){
 let X=physical(),n=D.T.length,begin=Date.now(),q=[],ids=new Map,prev=[],letter=[],wits=[],e=0,live=Uint8Array.from(D.F,x=>x?1:0),rev=D.T.map(()=>[]),rr=[];
 for(let i=0;i<n;i++)for(let v of D.T[i])rev[v].push(i);for(let i=0;i<n;i++)if(live[i])rr.push(i);for(let z=0;z<rr.length;z++)for(let u of rev[rr[z]])if(!live[u]){live[u]=1;rr.push(u)}
 function add(p,i,j,pr,x){let k=(p*n+i)*n+j;if(ids.has(k))return;ids.set(k,q.length);q.push(k);prev.push(pr);letter.push(x)}
 for(let p of X.starts)add(p,D.start,D.start,-1,-1);
 let seen=new Set;
 for(let z=0;z<q.length;z++){if(q.length>cap||Date.now()-begin>timeMs)return {exact:false,why:q.length>cap?"cap":"time",nodes:q.length,edges:e,processed:z,wits};
 let k=q[z],j=k%n,i=Math.floor(k/n)%n,p=Math.floor(k/(n*n));
 for(let [c,extra,oc]of X.F[p]){if(!(D.F[i]>>slot(c)&1))continue;let jo=extra===null?j:D.T[j][extra];if(D.F[jo]>>slot(oc)&1)continue;let qs=[],a=z;while(prev[a]>=0){qs.push(letter[a]);a=prev[a]}qs.reverse();let w=[qs,c],k=key(w);if(seen.has(k))continue;seen.add(k);let v=next(w);if(!accept(D,w)||accept(D,v))throw Error("false physical witness");wits.push([w,v]);if(wits.length>=batch)return {exact:true,pass:false,complete:false,nodes:q.length,edges:e,processed:z,wits}}
 for(let [r,x,y]of X.T[p]){let a=D.T[i][x];if(!live[a])continue;e++;add(r,a,D.T[j][y],z,x)}}
 return {exact:true,pass:!wits.length,complete:true,nodes:q.length,edges:e,processed:q.length,wits}
}
function greatest(D,data,{cap=200000,timeMs=20000,paths=32,early=true}={}){
 let X=physical(),n=D.T.length,M=n*11,q=[],ids=new Map,prev=[],letter=[],e=0,begin=Date.now();
 let rev=Array.from({length:M},()=>[]),eu=[],ev=[],en=[],ec=[],seenEdge=new Set,dead=new Int32Array(M).fill(-2),Q=[];
 const bit=w=>11*w[0].reduce((s,x)=>D.T[s][x],D.start)+slot(w[1]);
 let pos=[[[7],18],[[15],16],...data.pos],positive=new Map(pos.map(w=>[bit(w),w]));
 let sw=safety(D),badReason=new Map,negReason=new Map;
 for(let u=0;u<M;u++)if(!(D.A[Math.floor(u/11)]>>(u%11)&1)){dead[u]=-1;Q.push(u)}
 for(let u of sw.B.keys())if(dead[u]===-2){dead[u]=-1;Q.push(u);badReason.set(u,sw.word(u))}
 for(let w of data.neg)negReason.set(bit(w),w);
 let live=Uint8Array.from(D.A,x=>x?1:0),rr=[],back=D.T.map(()=>[]);for(let i=0;i<n;i++)for(let v of D.T[i])back[v].push(i);
 for(let i=0;i<n;i++)if(live[i])rr.push(i);for(let z=0;z<rr.length;z++)for(let u of back[rr[z]])if(!live[u]){live[u]=1;rr.push(u)}
 function add(p,i,j,pr,x){let k=(p*n+i)*n+j;if(ids.has(k))return;ids.set(k,q.length);q.push(k);prev.push(pr);letter.push(x)}
 function wordAt(z,c){let a=[];while(prev[z]>=0){a.push(letter[z]);z=prev[z]}a.reverse();return [a,c]}
 let propagation=0,found=new Set;
 function propagate(){while(propagation<Q.length){let v=Q[propagation++];if(positive.has(v))found.add(v);for(let k of rev[v]){let u=eu[k];if(dead[u]===-2){dead[u]=k;Q.push(u)}}}}
 propagate();
 function horn(u,v,z,c){if(u===v)return;let k=u*M+v;if(seenEdge.has(k))return;seenEdge.add(k);let j=eu.length;eu.push(u);ev.push(v);en.push(z);ec.push(c);rev[v].push(j);if(dead[v]!==-2&&dead[u]===-2){dead[u]=j;Q.push(u);propagate()}}
 for(let p of X.starts)add(p,D.start,D.start,-1,-1);
 let complete=true,processed=0,why=null;
 for(let z=0;z<q.length;z++){if(q.length>cap||Date.now()-begin>timeMs){complete=false;why=q.length>cap?"cap":"time";break}
 let k=q[z],j=k%n,i=Math.floor(k/n)%n,p=Math.floor(k/(n*n));
 for(let [c,extra,oc]of X.F[p]){let u=11*i+slot(c);if(!(D.A[i]>>slot(c)&1))continue;let jo=extra===null?j:D.T[j][extra];horn(u,11*jo+slot(oc),z,c)}
 for(let [r,x,y]of X.T[p]){let a=D.T[i][x];if(!live[a])continue;e++;add(r,a,D.T[j][y],z,x)}
 processed=z+1;if(early&&found.size>=paths){complete=false;why="exact-conflict";break}}
 let conflicts=[];
 for(let [u0,w]of positive){if(dead[u0]===-2)continue;let u=u0,chain=[];while(dead[u]>=0){let k=dead[u],v=ev[k],a=wordAt(en[k],ec[k]),b=next(a);if(bit(a)!==u||bit(b)!==v)throw Error("invalid Horn reconstruction");chain.push([a,b]);u=v}
 let ne=badReason.get(u)||negReason.get(u)|| (sw.B.has(u)?sw.word(u):null);let terminal=chain.length?chain.at(-1)[1]:w;
 // If terminal excluded by base/unknown sink, preserve exact actual implication.
 // Only mark a negative when an actual Bad continuation is verified.
 let h=ne?doom(ne,128):doom(terminal,128);if(!ne&&h>=0)ne=terminal;else if(ne&&h<0)ne=null;
 conflicts.push({positive:w,chain,negative:ne,forbiddenBit:u,terminal,doom:h});
 if(conflicts.length>=paths)break}
 let G=complete?{start:D.start,T:D.T,F:D.T.map((_,i)=>{let m=0;for(let c=0;c<11;c++)if(dead[11*i+c]===-2)m|=1<<c;return m})}:null;
 return {complete,why,nodes:q.length,processed,edges:e,horn:eu.length,deadBits:Q.length,deadPositive:found.size,seed:G&&accept(G,[[7],18]),G,conflicts,ms:Date.now()-begin,graph:{eu,ev,en,ec,rev,dead,wordAt,sw,bit}}
}
function update(A,data,ws,conflicts,{doomH=128,macro=8}={}){
 let C=core(A),po=new Set(data.pos.map(key)),ne=new Set(data.neg.map(key)),im=new Set(data.imp.map(([u,v])=>key(u)+">"+key(v))),added={neg:0,imp:0,pos:0};
 function neg(w){let k=key(w);if(!ne.has(k)&&!po.has(k)){data.neg.push(w);ne.add(k);added.neg++}}
 function imp(u,v){let k=key(u)+">"+key(v);if(!im.has(k)){data.imp.push([u,v]);im.add(k);added.imp++}}
 for(let c of conflicts){for(let [u,v]of c.chain)imp(u,v);if(c.negative)neg(c.negative)}
 for(let [u,v]of ws){let h=doom(u,doomH);if(h>=0){neg(u);let w=u;for(let j=1;j<=Math.min(h,macro);j++){w=next(w);if(C.final(C.run(w[0]))>>slot(w[1])&1)neg(w)}}else{imp(u,v);let w=v;for(let j=1;j<macro;j++)w=next(w);imp(u,w)}}
 return added
}

function addShortNeg(D,data,{maxLen=4,horizon=64,batch=3000}={}){
 let seen=new Set(data.neg.map(key)),pos=new Set(data.pos.map(key)),Q=[],tested=0,found=0,accepted=0,extra=[],bits=new Set;
 function visit(s,k){if(!k){for(let c of [null,0,2,4,6,8,10,12,14,16,18]){let b=slot(c),u=11*s+b;if(!(D.A[s]>>b&1))continue;let w=[Q.slice(),c],k=key(w);if(seen.has(k)||pos.has(k))continue;tested++;let h=doom(w,horizon);if(h<0)continue;found++;let p=!!(D.F[s]>>b&1);if(p)accepted++;
 // all currently accepted unsafe words first; one per allowed bit otherwise
 if(p||!bits.has(u)){bits.add(u);extra.push({w,p,h,u})}
 }return}
 for(let x=Q.length?0:1;x<19;x++){Q.push(x);visit(D.T[s][x],k-1);Q.pop()}}
 for(let k=1;k<=maxLen;k++)visit(D.start,k);
 extra.sort((a,b)=>Number(b.p)-Number(a.p)||a.h-b.h);
 let add=0;for(let {w}of extra.slice(0,batch)){let k=key(w);if(!seen.has(k)){seen.add(k);data.neg.push(w);add++}}
 return {tested,found,accepted,classes:bits.size,add}
}

const result=(function trial(api){
 const C=api.core({start:0,transitions:[Array(19).fill(0)],accept_masks:[2047]});
 let o=api.orbit(250);
 let s=[[0,0]],m=new Map([["0:0",0]]),T=[],A=[];
 function id(c,e){let k=c+":"+e;if(!m.has(k)){m.set(k,s.length);s.push([c,e])}return m.get(k)}
 for(let i=0;i<s.length;i++){let [c,e]=s[i];T.push(Array.from({length:19},(_,x)=>id(C.step(c,x),e===0&&x===7?1:e===0&&x===15?2:3)));A.push(C.final(c)|(e===1?1024:e===2?512:0))}
 let D={start:0,T,A,F:A};
 const run=(D,q)=>q.reduce((s,x)=>D.T[s][x],D.start);
 const monrun=(a,q)=>q.reduce((s,x)=>a[x]>>s&1,0);
 const prod=(D,a)=>{let p=[[D.start,0]],idx=new Map([[D.start*2,0]]),T=[],A=[];function add(u,v){let k=u*2+v;if(!idx.has(k)){idx.set(k,p.length);p.push([u,v])}return idx.get(k)}for(let i=0;i<p.length;i++){let [u,v]=p[i];T.push(D.T[u].map((w,x)=>add(w,a[x]>>v&1)));A.push(D.A[u])}return {start:0,T,A,F:A}};
 const lib=[];function add(a,label){lib.push({a,label})}
 for(let x=0;x<19;x++){for(let v of [0,1,3]){let a=Array(19).fill(2);a[x]=v;add(a,`letter ${x}: ${v}`)}let a=Array(19).fill(0);a[x]=3;add(a,`last=${x}`)}
 for(let x=0;x<19;x++)for(let y=x+1;y<19;y++)for(let v of [0,1,3])for(let w of [0,1,3]){let a=Array(19).fill(2);a[x]=v;a[y]=w;add(a,`letters ${x}:${v},${y}:${w}`)}
 function paths(D,g){let {eu,ev,en,ec,rev,dead,wordAt,sw,bit}=g.graph,M=dead.length,dist=new Int32Array(M).fill(-1),q=[];for(let u=0;u<M;u++)if(dead[u]===-1){q.push(u);dist[u]=0}for(let z=0;z<q.length;z++)for(let k of rev[q[z]])if(dist[eu[k]]<0){dist[eu[k]]=dist[q[z]]+1;q.push(eu[k])}
  let out=Array.from({length:M},()=>[]);for(let k=0;k<eu.length;k++)if(dist[eu[k]]===dist[ev[k]]+1)out[eu[k]].push(k);
  let res=[],seen=new Set;
  for(let t=0;t<o.length&&res.length<10;t++){let w=o[t],u0=bit(w);if(dist[u0]<0)continue;for(let variant=0;variant<2&&res.length<10;variant++){let u=u0,last=w,pairs=[],chain=[],v=variant;while(dist[u]>0){let list=out[u],k=list[v%list.length];v=Math.floor(v/list.length);let a=wordAt(en[k],ec[k]),b=api.next(a);if(bit(a)!==u||bit(b)!==ev[k])throw Error("edge mismatch");if(api.key(last)!==api.key(a))pairs.push([last,a]);chain.push([a,b]);last=b;u=ev[k]}let terminal=null;if((D.A[Math.floor(u/11)]>>(u%11)&1)&&sw.B.has(u)){terminal=sw.word(u);if(api.key(last)!==api.key(terminal))pairs.push([last,terminal])}
   if(!pairs.length)throw Error("genuine counterexample or omitted alias");
   let k=JSON.stringify(pairs);if(seen.has(k))continue;seen.add(k);res.push({age:t,distance:dist[u0],pairs,chain,terminal,forbiddenBit:u})
  }}
  return res;
 }
 function cover(D,paths){let L=paths.length,full=(1<<L)-1,map=new Map;for(let x of lib){let mask=0;for(let i=0;i<L;i++)if(paths[i].pairs.some(([u,v])=>monrun(x.a,u[0])!==monrun(x.a,v[0])))mask|=1<<i;if(!mask)continue;let old=map.get(mask);if(!old)map.set(mask,x);}
  const dp=Array(1<<L).fill(null);dp[0]=[];for(let i=0;i<=full;i++){if(dp[i]===null)continue;for(let [mask,x] of map){let j=i|mask;if(j!==i&&(dp[j]===null||dp[j].length>dp[i].length+1))dp[j]=[...dp[i],x]}}
  if(dp[full]===null)return {ok:false,L,masks:map.size};let selected=dp[full];return {ok:true,L,masks:map.size,count:selected.length,selected:selected.map(x=>({label:x.label,a:x.a,coverage:paths.map((p,i)=>p.pairs.some(([u,v])=>monrun(x.a,u[0])!==monrun(x.a,v[0]))?i:null).filter(i=>i!==null)}))};
 }
 const results=[];
 for(let round=0;round<4;round++){
  let g=api.greatest(D,{pos:o.slice(2),neg:[]},{cap:500000,timeMs:20000,paths:250,early:false});
  let row={round,states:D.T.length,complete:g.complete,why:g.why,nodes:g.nodes,edges:g.edges,horn:g.horn,deadPositiveBits:g.deadPositive,seed:g.seed,deadBits:g.deadBits};
  if(!g.complete){results.push(row);break}
  row.safe=api.safety(g.G).pass;let ck=api.exactCheck(g.G,{cap:500000,timeMs:20000});row.closed=ck.exact&&ck.complete&&ck.pass;row.acceptedAges=o.filter(w=>api.accept(g.G,w)).length;row.acceptingBits=g.G.F.reduce((k,x)=>k+x.toString(2).replaceAll("0","").length,0);
  if(!row.safe||!row.closed)throw Error("greatest mask independent check failed");
  if(g.seed){row.certificate=g.G;results.push(row);break}
  const ps=paths(D,g),h=cover(D,ps);row.conflicts=ps;row.hitting=h;results.push(row);if(!h.ok||round===3)break;
  for(let {a} of h.selected)D=prod(D,a);
 }
 // Every permutation of q has identical action under commuting letter maps.
 // A collision of such a pair in the final skeleton obstructs every commuting extension.
 let hit=null,tested=0;
 for(let t=2;t<o.length&&!hit;t++){let [q,c]=o[t];if(q.length>8)break;let z=run(D,q),cnt=Array(19).fill(0);for(let x of q)cnt[x]++;let w=[];
 function dfs(){if(hit)return;if(w.length===q.length){if(run(D,w)!==z||w.every((x,i)=>x===q[i]))return;tested++;let h=api.doom([w,c],64);if(h>=0){let a=[w.slice(),c],chain=[a];for(let i=0;i<h;i++)chain.push(api.next(chain.at(-1)));hit={age:t,positive:o[t],alias:a,doom:h,chain,baseState:z};}return}for(let x=w.length?0:1;x<19&&!hit;x++)if(cnt[x]){cnt[x]--;w.push(x);dfs();w.pop();cnt[x]++}}
 dfs()}
 return {source:"5b8c9237add0cf1d6790883a7d7017608c4a06dc",scope:"Independent residue-only baseline, not recovered 734/883-state skeleton",monitorLibrary:lib.length,results,commutingExtension:{tested,hit},finalSkeleton:D};
})({physical,safety,greatest,orbit,next,bad,slot,accept,key,exactCheck,core,doom});
console.log(JSON.stringify(result,null,2));
