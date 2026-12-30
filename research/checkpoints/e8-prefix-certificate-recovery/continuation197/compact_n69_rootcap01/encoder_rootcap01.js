function compactCycleCNF(n,u,ports,laps=3,selectMassThreeCycle=true) {
if(!Number.isSafeInteger(n)||n<2||!Number.isSafeInteger(laps)||laps<1)throw Error("Invalid positive width/laps");
if(!Array.isArray(ports)||ports.length!==80||ports.some(p=>p.length!==3||![0,1].includes(p[0])||![0,1].includes(p[1])||!Number.isInteger(p[2])||p[2]<0||p[2]>9))throw Error("Invalid exact port row");
if(n!==69||u!==0||laps!==1||selectMassThreeCycle!==false)throw Error("Only n69/u0/one80-step/massfalse root-cap application is selected");
const rootCapWidth=32;
const rootCenterRows=[[0,9,16,9,0],[10,6,6,10],[0,13,13,0],[10,4,8,4,10]];
const rootCapPorts=[[1,0,1],[0,1,0],[1,0,9],[0,1,0]];
const rootCapObservations=[];
let variables=1;const clauses=[[1]],memo=new Map(),nodes=[];const fresh=()=>++variables;
const add=c=>{const xs=[...new Set(c)];if(xs.includes(1)||xs.some(x=>xs.includes(-x)))return;clauses.push(xs.filter(x=>x!==-1));};
const and=(a,b)=>{if(a===-1||b===-1||a===-b)return -1;if(a===1)return b;if(b===1||a===b)return a;if(a>b)[a,b]=[b,a];const k="a:"+a+":"+b;if(memo.has(k))return memo.get(k);const z=fresh();memo.set(k,z);add([-z,a]);add([-z,b]);add([z,-a,-b]);nodes.push({z,op:"and",a,b});return z;};
const or=(a,b)=>-and(-a,-b);
const xor=(a,b)=>{if(a===-1)return b;if(b===-1)return a;if(a===1)return -b;if(b===1)return -a;if(a===b)return -1;if(a===-b)return 1;if(a>b)[a,b]=[b,a];const k="x:"+a+":"+b;if(memo.has(k))return memo.get(k);const z=fresh();memo.set(k,z);add([-a,-b,-z]);add([a,b,-z]);add([a,-b,z]);add([-a,b,z]);nodes.push({z,op:"xor",a,b});return z;};
const bits=(x,k)=>Array.from({length:k},(_,i)=>(x&(1<<i))?1:-1);const equal=(a,b)=>{add([-a,b]);add([a,-b]);};const pin=(a,b)=>add([b?a:-a]);
const normDigit=(q,cin)=>{let c=cin;const z=q.map(v=>{const x=xor(v,c);c=and(v,c);return x;});const cout=or(z[4],and(z[3],or(z[2],z[1])));return {d:[z[0],xor(z[1],cout),xor(z[2],and(cout,-z[1])),xor(z[3],and(cout,or(z[1],z[2])))],c:cout};};
const sumDigits=(a,b)=>{if(a.every((v,i)=>v===b[i]))return [-1,...a];let c=-1;const q=[];for(let i=0;i<4;i++){const x=xor(a[i],b[i]);q.push(xor(x,c));c=or(and(a[i],b[i]),and(x,c));}q.push(c);return q;};
const half=Array.from({length:Math.ceil(n/2)},()=>Array.from({length:5},fresh));for(const q of half){add([-q[4],-q[3]]);add([-q[4],-q[2]]);add([-q[4],-q[1],-q[0]]);}
const mirror=(h,L)=>h.concat(h.slice(0,Math.floor(L/2)).reverse());let q=mirror(half,n);const stageMeta=[],lapHalves=[half];
for(let t=0;t<80*laps;t++){const [lo,hi,delay]=ports[t%80];let c=lo?1:-1;const ds=[];const carries=[c];for(const v of q){const z=normDigit(v,c);ds.push(z.d);c=z.c;carries.push(c);}pin(c,hi);
const rootPhase=t%4,rootRight=q.length-rootCapWidth;
rootCapObservations.push({
 t,phase:rootPhase,sourceWidth:q.length,cuts:[rootCapWidth,rootRight],
 middle:q.slice(rootCapWidth,rootRight).map(v=>v.slice()),
 normalizationCarries:carries.slice(),
 carryLiterals:[carries[rootCapWidth],carries[rootRight]],
 delay:rootPhase===0
  ?{kind:"normalized_digit",index:rootCapWidth,literals:ds[rootCapWidth].slice()}
  :rootPhase===2
   ?{kind:"normalized_digit",index:rootRight,literals:ds[rootRight].slice()}
   :{kind:"constant_zero",index:null,literals:[],value:0}
});
if(t%4===0){for(let j=0;j<4;j++)pin(ds[0][j],!!(delay&(1<<j)));ds.shift();}else if(t%2===0)ds.push(bits(delay,4));
const h=[];for(let i=0;i<Math.ceil(ds.length/2);i++)h.push(sumDigits(ds[i],ds[ds.length-1-i]));q=mirror(h,ds.length);stageMeta.push({t,width:q.length,variables,clauses:clauses.length});if(t%80===79)lapHalves.push(h);}
if(q.length!==n)throw Error("Core width changed after selected laps");for(let i=0;i<half.length;i++)for(let j=0;j<5;j++)equal(half[i][j],q[i][j]);
const selectedFilters=[];
if(selectMassThreeCycle){
 if(laps!==3||u!==0||n%2!==0)throw Error("Selected mass cycle requires three laps, u0, even width");
 const states=[];
 for(let k=0;k<3;k++){
  const h=lapHalves[k];
  const choices=h.map(q=>Array.from({length:19},(_,v)=>{
   const raw=v;let eq=1;
   for(let j=0;j<5;j++)eq=and(eq,(raw&(1<<j))?q[j]:-q[j]);
   return {v,eq};
  }));
  const residueFold=(m,alternating)=>{
   let state=Array.from({length:m},(_,r)=>r===0?1:-1);
   for(let i=0;i<h.length;i++){
    const next=Array.from({length:m},fresh);add(next);
    for(let a=0;a<m;a++)for(let b=a+1;b<m;b++)add([-next[a],-next[b]]);
    for(let r=0;r<m;r++)for(const {v,eq} of choices[i]){
     const target=((r+(alternating&&i%2?-v:v))%m+m)%m;
     add([-state[r],-eq,next[target]]);
    }
    state=next;
   }
   return state;
  };
  states.push(residueFold(9,false));
 }
 add([states[0][0],states[0][2]]);
 for(let k=0;k<3;k++)for(let r=0;r<9;r++)add([-states[k][r],states[(k+1)%3][(4*r+6)%9]]);
 selectedFilters.push("full half mass0,6,3 or2,5,8 modulo9");
}
const originalPrefix={variables,clauses:clauses.length,nodes:nodes.length};
const rootCapUnitLiterals=[];
let rootCoefficientPinCalls=0,rootCarryPinCalls=0,rootDelayPinCalls=0;
if(rootCapObservations.length!==80)throw Error("Incomplete original pre-step observation table");
for(const observation of rootCapObservations){
 const phase=observation.phase,center=rootCenterRows[phase],port=rootCapPorts[phase];
 if(observation.t<0||observation.t>=80||phase!==observation.t%4||
    observation.sourceWidth!==2*rootCapWidth+center.length||
    observation.cuts[0]!==rootCapWidth||
    observation.cuts[1]!==observation.sourceWidth-rootCapWidth||
    observation.middle.length!==center.length||
    observation.normalizationCarries.length!==observation.sourceWidth+1||
    observation.carryLiterals[0]!==observation.normalizationCarries[observation.cuts[0]]||
    observation.carryLiterals[1]!==observation.normalizationCarries[observation.cuts[1]])
  throw Error("Wrong original root-cap observation shape");
 for(let i=0;i<center.length;i++){
  const word=observation.middle[i];
  if(word.length!==5)throw Error("Wrong original coefficient width");
  for(let j=0;j<5;j++){
   const expected=!!(center[i]&(1<<j)),literal=word[j];
   rootCapUnitLiterals.push(expected?literal:-literal);pin(literal,expected);rootCoefficientPinCalls++;
  }
 }
 for(let side=0;side<2;side++){
  const expected=!!port[side],literal=observation.carryLiterals[side];
  rootCapUnitLiterals.push(expected?literal:-literal);pin(literal,expected);rootCarryPinCalls++;
 }
 if(phase===0||phase===2){
  const observed=observation.delay;
  if(observed.kind!=="normalized_digit"||observed.literals.length!==4||
     observed.index!==(phase===0?rootCapWidth:observation.sourceWidth-rootCapWidth))
   throw Error("Wrong original phase-specific delay index");
  for(let j=0;j<4;j++){
   const expected=!!(port[2]&(1<<j)),literal=observed.literals[j];
   rootCapUnitLiterals.push(expected?literal:-literal);pin(literal,expected);rootDelayPinCalls++;
  }
 }else if(observation.delay.kind!=="constant_zero"||observation.delay.index!==null||
          observation.delay.literals.length!==0||observation.delay.value!==0||port[2]!==0){
  throw Error("Odd-phase delay must remain constant zero");
 }
}
if(variables!==originalPrefix.variables||nodes.length!==originalPrefix.nodes)
 throw Error("Root-cap suffix allocated a variable or arithmetic gate");
const rootCapApplication={
 schema:"p196.compact.n69.root-cap-observations.v1",
 capWidth:rootCapWidth,centerRows:rootCenterRows,rootPorts:rootCapPorts,
 observedBeforeOriginalStep:true,observedBeforeOriginalDigitEdit:true,
 originalPrefix,observations:rootCapObservations,unitLiterals:rootCapUnitLiterals,
 rawPinCalls:{coefficientBits:rootCoefficientPinCalls,carryBits:rootCarryPinCalls,
  delayBits:rootDelayPinCalls,total:rootCapUnitLiterals.length},
 simplifiedSuffixClauses:clauses.length-originalPrefix.clauses,
 addedVariables:variables-originalPrefix.variables,addedNodes:nodes.length-originalPrefix.nodes,
 hardFinalEquality:true,allMass:true
};
return {n,u,laps,variables,clauses,initialHalf:half,lapHalves,nodes,stageMeta,selectedFilters,rootCapApplication};
}
