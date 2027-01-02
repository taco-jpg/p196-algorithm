// Two independent finite linear computations over GF(2), no orbit horizons.
console.log("homogeneous");{

// Exact mod2 nearest-neighbour cohomology with true width and spatial parity.
const bit=i=>1n<<BigInt(i), even=x=>x%2===0, digit=x=>0<=x&&x<=9;
let vars=[],ix=new Map;
function feature(k){if(!ix.has(k)){ix.set(k,vars.length);vars.push(k)}return bit(ix.get(k))}
function H(p,q){return even(q)?0n:feature("H:"+p+":"+q)}
function W(p,j,a,b){return even(a)&&even(b)?0n:feature("W:"+p+":"+j+":"+a+":"+b)}
function T(p,j,q,c){return even(q)?0n:feature("T:"+p+":"+j+":"+q+":"+c)}
// Pre-allocate all features in stable order.
for(let p=0;p<2;p++)for(let q=0;q<=18;q++)H(p,q);
for(let p=0;p<2;p++)for(let j=0;j<2;j++)for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)W(p,j,a,b);
for(let p=0;p<2;p++)for(let j=0;j<2;j++)for(let q=0;q<=18;q++)for(let c of p?Array.from({length:10},(_,i)=>2*i):[20])T(p,j,q,c);
const N=vars.length;
const piv=new Map;
let eqCount=0;
function reduce(x){while(x){let p=x.toString(2).length-1;let y=piv.get(p);if(y===undefined)return x;x^=y}return 0n}
function add(x){eqCount++;x=reduce(x);if(x){piv.set(x.toString(2).length-1,x);return true}return false}
const pack=(l,h,a,b,z,j)=>(((((l*2+h)*19+a)*19+b)*10+z)*2+j);
function unpack(k){let j=k%2;k>>=1;let z=k%10;k=Math.floor(k/10);let b=k%19;k=Math.floor(k/19);let a=k%19;k=Math.floor(k/19);return [k>>1,k&1,a,b,z,j]}
let reports=[];
for(let p=0;p<2;p++)for(let g=0;g<2;g++){
 let op=p^g,seen=new Map,todo=[];
 function visit(k,v){
  if(seen.has(k)){add(seen.get(k)^v);return;}
  seen.set(k,reduce(v));todo.push(k);
 }
 for(let q=1;q<=18;q++)for(let hn=0;hn<2;hn++){
  let ln=Math.floor(q/10),L=q-10*ln,Z=q+hn-10*g;
  if(!digit(Z))continue;
  let r=g?1+L:L+Z;
  visit(pack(ln,hn,q,r,Z,0),H(p,q)^H(op,r));
 }
 let numEdges=0,terms=0;
 for(let i=0;i<todo.length;i++){
  let k=todo[i],[l,h,a,b,z,j]=unpack(k),v=seen.get(k),jj=j^1;
  for(let q=0;q<=18;q++)for(let hn=0;hn<2;hn++){
   let ln=Math.floor((q+l)/10),L=q+l-10*ln,Z=q+hn-10*h;
   if(!digit(Z))continue;
   let r=g?L+z:L+Z;
   numEdges++;
   visit(pack(ln,hn,q,r,Z,jj),v^W(p,jj,a,q)^W(op,jj,b,r));
  }
  if(!p&&l===h){
   add(v^T(p,j,a,20)^T(op,j,b,g?2*z:20));terms++;
  }else if(p){
   for(let c=0;c<=18;c+=2){
    let D=c+l-10*h;if(!digit(D))continue;
    if(g){let r=D+z;add(v^T(p,j,a,c)^W(op,jj,b,r)^T(op,jj,r,20));}
    else add(v^T(p,j,a,c)^T(op,j,b,2*D));
    terms++;
   }
  }
 }
 reports.push({sourceOdd:p,growth:g,states:seen.size,edges:numEdges,terms,rank:piv.size,equations:eqCount});
}
console.log({N,reports});
let witness=null,spanChecks=0;
// all physical folded words; span of path features + tails.
for(let p=0;p<2;p++){
 let seen=new Map,todo=[];
 function visit(a,j,v,path){
  let k=a*2+j;
  if(seen.has(k)){
   let old=seen.get(k);
   spanChecks++;
   if(!witness&&reduce(old.v^v))witness={kind:"cycle",p,path,old:old.path,v:old.v^v};
  }else{seen.set(k,{v,path});todo.push(k)}
 }
 for(let q=1;q<=18;q++)visit(q,0,H(p,q),[q]);
 for(let i=0;i<todo.length;i++){
  let k=todo[i],a=k>>1,j=k&1,{v,path}=seen.get(k);
  for(let q=0;q<=18;q++)visit(q,j^1,v^W(p,j^1,a,q),path.concat(q));
  for(let c of p?Array.from({length:10},(_,i)=>2*i):[20]){
   spanChecks++;let w=v^T(p,j,a,c);
   if(!witness&&reduce(w))witness={kind:"word",p,path,c,v:w};
  }
 }
}
if(witness)throw Error("homogeneous physical charge");
if(N!==1260||piv.size!==1224||spanChecks!==1822)throw Error("homogeneous counts");
if(witness)console.log({witness:{...witness,v:witness.v.toString(16)},spanChecks});
else console.log({allPhysicalChargesZero:true,spanChecks,rank:piv.size,free:N-piv.size});

}
console.log("time-varying");{

// Exact mod2 nearest-neighbour cohomology with true width and spatial parity.
const bit=i=>1n<<BigInt(i), even=x=>x%2===0, digit=x=>0<=x&&x<=9;
let vars=[],ix=new Map;
function feature(k){if(!ix.has(k)){ix.set(k,vars.length);vars.push(k)}return bit(ix.get(k))}
function H(p,q){return even(q)?0n:feature("H:"+p+":"+q)}
function W(p,j,a,b){return even(a)&&even(b)?0n:feature("W:"+p+":"+j+":"+a+":"+b)}
function T(p,j,q,c){return even(q)?0n:feature("T:"+p+":"+j+":"+q+":"+c)}
// Pre-allocate all features in stable order.
for(let p=0;p<2;p++)for(let q=0;q<=18;q++)H(p,q);
for(let p=0;p<2;p++)for(let j=0;j<2;j++)for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)W(p,j,a,b);
for(let p=0;p<2;p++)for(let j=0;j<2;j++)for(let q=0;q<=18;q++)for(let c of p?Array.from({length:10},(_,i)=>2*i):[20])T(p,j,q,c);
const N=vars.length;
const piv=new Map;
let eqCount=0;
function reduce(x){while(x){let p=x.toString(2).length-1;let y=piv.get(p);if(y===undefined)return x;x^=y}return 0n}
function add(x){eqCount++;x=reduce(x);if(x){piv.set(x.toString(2).length-1,x);return true}return false}
const pack=(l,h,a,b,z,j)=>(((((l*2+h)*19+a)*19+b)*10+z)*2+j);
function unpack(k){let j=k%2;k>>=1;let z=k%10;k=Math.floor(k/10);let b=k%19;k=Math.floor(k/19);let a=k%19;k=Math.floor(k/19);return [k>>1,k&1,a,b,z,j]}
let reports=[];
for(let p=0;p<2;p++)for(let g=0;g<2;g++){
 let op=p^g,seen=new Map,todo=[];
 function visit(k,v){
  if(seen.has(k)){add(seen.get(k)^v);return;}
  seen.set(k,reduce(v));todo.push(k);
 }
 for(let q=1;q<=18;q++)for(let hn=0;hn<2;hn++){
  let ln=Math.floor(q/10),L=q-10*ln,Z=q+hn-10*g;
  if(!digit(Z))continue;
  let r=g?1+L:L+Z;
  visit(pack(ln,hn,q,r,Z,0),H(p,q)^(H(op,r)<<BigInt(N)));
 }
 let numEdges=0,terms=0;
 for(let i=0;i<todo.length;i++){
  let k=todo[i],[l,h,a,b,z,j]=unpack(k),v=seen.get(k),jj=j^1;
  for(let q=0;q<=18;q++)for(let hn=0;hn<2;hn++){
   let ln=Math.floor((q+l)/10),L=q+l-10*ln,Z=q+hn-10*h;
   if(!digit(Z))continue;
   let r=g?L+z:L+Z;
   numEdges++;
   visit(pack(ln,hn,q,r,Z,jj),v^W(p,jj,a,q)^(W(op,jj,b,r)<<BigInt(N)));
  }
  if(!p&&l===h){
   add(v^T(p,j,a,20)^(T(op,j,b,g?2*z:20)<<BigInt(N)));terms++;
  }else if(p){
   for(let c=0;c<=18;c+=2){
    let D=c+l-10*h;if(!digit(D))continue;
    if(g){let r=D+z;add(v^T(p,j,a,c)^((W(op,jj,b,r)^T(op,jj,r,20))<<BigInt(N)));}
    else add(v^T(p,j,a,c)^(T(op,j,b,2*D)<<BigInt(N)));
    terms++;
   }
  }
 }
 reports.push({sourceOdd:p,growth:g,states:seen.size,edges:numEdges,terms,rank:piv.size,equations:eqCount});
}
console.log({N,reports});


const Rrows=[...piv.values()];
function reduced(x,P){while(x){let k=x.toString(2).length-1,y=P.get(k);if(y===undefined)return x;x^=y}return 0n}
function addTo(x,P){x=reduced(x,P);if(x)P.set(x.toString(2).length-1,x)}
function project(C){let P=new Map;for(let x of Rrows)addTo(x,P);for(let x of C.values())addTo(x<<BigInt(N),P);return new Map([...P].filter(([k])=>k<N));}
let C=new Map,steps=[];
for(let i=0;i<=N;i++){let D=project(C);for(let x of C.values())if(reduced(x,D))throw Error("nonmonotone");steps.push(D.size);if(D.size===C.size){C=D;break}C=D;}
console.log({projectionRanks:steps,free:N-C.size});
let witness=null,spanChecks=0;
// all physical folded words; span of path features + tails.
for(let p=0;p<2;p++){
 let seen=new Map,todo=[];
 function visit(a,j,v,path){
  let k=a*2+j;
  if(seen.has(k)){
   let old=seen.get(k);
   spanChecks++;
   if(!witness&&reduced(old.v^v,C))witness={kind:"cycle",p,path,old:old.path,v:old.v^v};
  }else{seen.set(k,{v,path});todo.push(k)}
 }
 for(let q=1;q<=18;q++)visit(q,0,H(p,q),[q]);
 for(let i=0;i<todo.length;i++){
  let k=todo[i],a=k>>1,j=k&1,{v,path}=seen.get(k);
  for(let q=0;q<=18;q++)visit(q,j^1,v^W(p,j^1,a,q),path.concat(q));
  for(let c of p?Array.from({length:10},(_,i)=>2*i):[20]){
   spanChecks++;let w=v^T(p,j,a,c);
   if(!witness&&reduced(w,C))witness={kind:"word",p,path,c,v:w};
  }
 }
}
if(witness)throw Error("time-varying physical charge");
if(N!==1260||piv.size!==2448||C.size!==1224||steps.join(",")!=="1224,1224"||spanChecks!==1822)throw Error("projected counts");
if(witness)console.log({witness:{...witness,v:witness.v.toString(16)},spanChecks});
else console.log({allPhysicalChargesZero:true,spanChecks,rank:C.size,free:N-C.size});

}

{
const rev=x=>BigInt(x.toString().split("").reverse().join(""));
function fold(n){let s=n.toString().split("").map(Number);return {q:s.slice(0,Math.floor(s.length/2)).map((v,i)=>v+s[s.length-1-i]),c:s.length%2?2*s[(s.length-1)/2]:20}}
function exactLocal(n){let s=n.toString().split("").map(Number).reverse(),L=s.length,raw=s.map((x,i)=>x+s[L-1-i]),d=[],cc=[0];for(let i=0;i<L;i++){d.push((raw[i]+cc[i])%10);cc.push(Math.floor((raw[i]+cc[i])/10))}
 let g=cc[L],p=L%2,out=[],Hprev=0;
 for(let i=0;i<Math.floor(L/2);i++){
  let q=raw[i],l=cc[i],h=cc[L-i],ln=cc[i+1],hn=cc[L-1-i],lo=q+l-10*ln,hi=q+hn-10*h;
  out.push(g?(i===0?1+lo:lo+Hprev):lo+hi);Hprev=hi;
 }
 let C=20;
 if(p){let i=(L-1)/2,D=raw[i]+cc[i]-10*cc[i+1];if(g)out.push(D+Hprev);else C=2*D;}
 else if(g)C=2*Hprev;
 let target=fold(n+rev(n));if(out.join(",")!==target.q.join(",")||C!==target.c)throw Error("literal transducer");
}
let seed=1829691,count=0,cols=0;
for(let L=2;L<=30;L++)for(let j=0;j<150;j++){let n=1n+BigInt(j%9);for(let i=1;i<L;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;n=10n*n+BigInt(seed%10)}
 exactLocal(n);count++;cols+=Math.floor(L/2)}
console.log({literalCases:count,ordinaryColumns:cols});
}
