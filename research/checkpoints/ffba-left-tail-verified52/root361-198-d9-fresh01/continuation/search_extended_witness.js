const result = (() => {

function exitCarry(A,c){ for(const a of A)c=Math.floor((a+c)/10); return c; }
function digits(A,c){const out=[];for(const a of A){out.push((a+c)%10);c=Math.floor((a+c)/10);}return out;}
function aligned(A,l,h){const d=digits(A,l),r=digits([...A].reverse(),h).reverse();return d.map((x,i)=>x+r[i]);}
function paddedScan(A,i,j,p,t){const d=[...digits(A,i),t+exitCarry(A,i)],r=[p,...digits([...A].reverse(),j).reverse()];return d.map((x,k)=>x+r[k]);}
function same(A,B){return JSON.stringify(A)===JSON.stringify(B);}
function bounded(A){return A.every(x=>x>=0&&x<=18);}
function terminalWitness(W,b){
 let states=new Map();
 for(let i=0;i<=1;i++)for(let r=0;r<=1;r++){const p=b+r-i;if(p>=0)states.set(i+","+r+","+p,{c:i,r,p,F:[],initial_i:i,initial_p:p});}
 for(const a of W){
  const next=new Map();
  for(const st of states.values()){
   const d=a-st.p;
   if(d<0||d>9)continue;
   for(const x of [d-st.c,d-st.c+10])if(x>=0&&x<=18)
    for(let rn=0;rn<=1;rn++)if(Math.floor((x+rn)/10)===st.r){
     const c=Math.floor((x+st.c)/10),p=(x+rn)%10,key=c+","+rn+","+p;
     if(!next.has(key))next.set(key,{c,r:rn,p,F:[...st.F,x],initial_i:st.initial_i,initial_p:st.initial_p});
    }
  }
  states=next;if(states.size===0)return null;
 }
 for(const st of states.values())if(st.r===0&&8+st.c+st.p===16){
  if(!same(paddedScan(st.F,st.initial_i,0,st.initial_p,8),[...W,16]))throw Error("Terminal witness output mismatch");
  if(st.initial_p+st.initial_i!==b+exitCarry([...st.F].reverse(),0))throw Error("Terminal witness port mismatch");
  return {F:st.F,i:st.initial_i,p:st.initial_p};
 }
 return null;
}
function residualCandidate(A){
 if(exitCarry([...A].reverse(),0)!==1)return null;
 const aState=terminalWitness([...A,4,10],8);if(!aState)return null;
 const I=aligned(A,1,0),c=exitCarry([...I].reverse(),0);
 const PP=paddedScan(I,0,0,c,8);if(PP.at(-1)!==16)return null;
 const P=PP.slice(0,-1);if(!bounded(P))return null;
 const pState=terminalWitness([...P,16,16],0);if(!pState)return null;
 const b=exitCarry([...P].reverse(),1),N=aligned(P,0,1),d=exitCarry([...N].reverse(),1);
 const Z=paddedScan(N,0,1,b+d,4);if(!bounded(Z))return null;
 const zState=terminalWitness([...Z,13],b);if(!zState)return null;
 const z=exitCarry([...Z].reverse(),1),Y=aligned(Z,0,1),e=exitCarry([...Y].reverse(),0);
 const HH=paddedScan(Y,1,0,5+2*b+z+e,2);if(HH.at(-1)!==4)return null;
 const H=HH.slice(0,-1);if(!bounded(H))return null;
 const hState=terminalWitness([...H,4,10],6+2*b+z);if(!hState)return null;
 const S0=[9,9,...A],P0=[3,0,...P],Z0=[13,7+b,...Z],H0=[15,12+2*b+z,...H];
 const original_states=[
 terminalWitness([...S0,4,10],8),terminalWitness([...P0,16,16],3),
 terminalWitness([...Z0,13],6),terminalWitness([...H0,4,10],9)
 ];
 const I0=aligned(S0,1,0),N0=aligned(P0,1,1),Y0=aligned(Z0,0,1);
 const original_maps=[
 same(paddedScan(I0,0,0,3+exitCarry([...I0].reverse(),0),8),[...P0,16]),
 same(paddedScan(N0,0,1,6+exitCarry([...N0].reverse(),1),4),Z0),
 same(paddedScan(Y0,1,0,8+exitCarry([...Y0].reverse(),0),2),[...H0,4])
 ];
 return {A,P,Z,H,b,z,e,c,d,residual_states:[aState,pState,zState,hState],original_words:{S:S0,P:P0,Z:Z0,H:H0},original_states,original_maps};
}

function leadingCandidate(w){
 const T=w.original_words.H,r=12,cT=exitCarry([...T].reverse(),0),x=2*(r-10)+cT;
 const B=aligned(T,1,0),E=[x,...B],uu=paddedScan(E,1,0,7+exitCarry([...E].reverse(),0),8);
 const fail=[];
 if(!bounded(B)||!bounded(uu))fail.push("bound50");
 if(uu.at(-1)!==16)fail.push("terminal50");
 const U=uu.slice(0,-1),F=aligned(U,1,1),vv=paddedScan(F,1,1,9,4);
 if(!bounded(U)||!bounded(F)||!bounded(vv))fail.push("bound52");
 if(vv.at(-1)!==10)fail.push("terminal52");
 const V=vv.slice(0,-1);
 if(exitCarry([r,...T],0)!==0||exitCarry([r,...T].reverse(),0)!==1||
 exitCarry(T,1)!==0||exitCarry([...U].reverse(),1)!==1||
 exitCarry([...E].reverse(),0)!==0||exitCarry([...F].reverse(),1)!==0||
 exitCarry([...V].reverse(),1)!==1||exitCarry(V,0)!==1)fail.push("ports");
 return {r,x,T,B,U,F,V,terminal50:uu.at(-1),terminal52:vv.at(-1),fail};
}
function scanSmall(maxLength){
 const records=[],winners=[];const failExamples={};
 for(let n=1;n<=maxLength;n++){
  const row={length:n,total:0,residual:0,original:0,terminal50:0,terminal52:0,fullLeadingNumeric:0};
  const total=19**n;
  for(let k=0;k<total;k++){
   let q=k;const A=[];for(let j=0;j<n;j++){A.push(q%19);q=Math.floor(q/19);}
   row.total++;const w=residualCandidate(A);if(!w)continue;row.residual++;
   if(!w.original_states.every(Boolean)||!w.original_maps.every(Boolean))continue;row.original++;
   const g=leadingCandidate(w);
   if(g.terminal50===16)row.terminal50++;if(g.terminal52===10)row.terminal52++;
   for(const f of g.fail)if(!failExamples[f])failExamples[f]={A,...g};
   if(g.fail.length===0){row.fullLeadingNumeric++;winners.push({w,g});}
  }
  records.push(row);
 }
 return {scope:"Finite local list constraints only; zero Lean execution; no original orbit membership",records,winners,failExamples};
}
return scanSmall(5);

})();
console.log(JSON.stringify(result, null, 2));
