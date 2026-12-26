function inverseFoldedRows(q,limit=20000) {
 const key=x=>x.join(",");
 if(!q.length||q.some((v,i)=>!Number.isInteger(v)||v<0||v>18||v!==q[q.length-1-i]))throw Error("invalid target row");
 const found=[],seen=new Set();let truncated=false,examined=0;
 const forward=p=>{let c=0;const d=[];for(const x of p){const y=x+c;d.push(y%10);c=Math.floor(y/10);}if(c)d.push(c);return d.map((v,i)=>v+d[d.length-1-i]);};
 const add=(half,mid,L,growth)=>{const p=mid===null?[...half,...half.slice().reverse()]:[...half,mid,...half.slice().reverse()];if(p.length!==L||p[0]<1||L%2&&p[Math.floor(L/2)]%2)throw Error("bad admissible inverse");if(key(forward(p))!==key(q))throw Error("inverse forward mismatch");const k=key(p);if(!seen.has(k)){seen.add(k);found.push({row:p,growth});if(found.length>=limit)truncated=true;}};
 const L=q.length,m=Math.floor(L/2);
 function ng(i,a,b,half) {
  if(truncated)return;examined++;
  if(i===m){if(L%2===0){if(a===b)add(half,null,L,0);}else for(let x=0;x<=18;x+=2){if(i===0&&x===0)continue;if(Math.floor((x+a)/10)===b&&2*((x+a)%10)===q[i])add(half,x,L,0);}return;}
  for(let x=i===0?1:0;x<=18;x++)for(let y=0;y<=1;y++)if(Math.floor((x+y)/10)===b&&(x+a)%10+(x+y)%10===q[i])ng(i+1,Math.floor((x+a)/10),y,[...half,x]);
 }
 ng(0,0,0,[]);
 const G=q.length-1,gm=Math.floor(G/2);
 function grow(i,a,b,half){
  if(truncated)return;examined++;
  if(i===gm){
   if(G%2===0){if(a===b&&2*((half[half.length-1]+a)%10)===q[i])add(half,null,G,1);}
   else for(let x=0;x<=18;x+=2)if(Math.floor((x+a)/10)===b&&(x+a)%10+(half[half.length-1]+b)%10===q[i])add(half,x,G,1);
   return;
  }
  const prev=half[half.length-1];
  for(let x=0;x<=18;x++)for(let y=0;y<=1;y++)if(Math.floor((x+y)/10)===b&&(x+a)%10+(prev+b)%10===q[i])grow(i+1,Math.floor((x+a)/10),y,[...half,x]);
 }
 if(G===1){for(let x=2;x<=18;x+=2)if(Math.floor(x/10)===1&&x%10+1===q[0])add([],x,G,1);}
 else if(G>=2)for(let x=1;x<=18;x++)for(let b=0;b<=1;b++)if(Math.floor((x+b)/10)===1&&x%10+1===q[0])grow(1,Math.floor(x/10),b,[x]);
 return{rows:found,truncated,examined};
}

function realizeResidueZero(q,steps) {
 const L=q.length,m=Math.floor(L/2);
 let states=new Map([["0,false",[]]]);
 for(let i=0;i<m;i++){
  const next=new Map();
  for(const [key,path]of states){const[r0,as]=key.split(",");for(let lo=Math.max(0,q[i]-9);lo<=Math.min(9,q[i]);lo++){
   const hi=q[i]-lo;if(i===0&&hi===0)continue;
   const sign=i%2===0?1:-1,contribution=sign*(L%2?lo+hi:lo-hi),r=((Number(r0)+contribution)%11+11)%11,asym=as==="true"||lo!==hi,k=r+","+asym;
   if(!next.has(k))next.set(k,[...path,{lo,hi}]);
  }}states=next;
 }
 const center=L%2?q[m]/2:0;if(!Number.isInteger(center)||center>9)return null;
 const wanted=((-(m%2===0?1:-1)*center)%11+11)%11;
 const path=states.get(wanted+",true");if(!path)return null;
 const digits=Array(L).fill(0);path.forEach((r,i)=>{digits[i]=r.lo;digits[L-1-i]=r.hi;});if(L%2)digits[m]=center;
 const seed=BigInt(digits.slice().reverse().join("")),rev=n=>BigInt(String(n).split("").reverse().join(""));
 const orbit=[],rows=[],growth=[];let n=seed,firstPalindrome=null;
 for(let t=0;t<=steps;t++){orbit.push(String(n));if(firstPalindrome===null&&n===rev(n))firstPalindrome=t;const d=Array.from(String(n),Number).reverse();rows.push(d.map((v,i)=>v+d[d.length-1-i]));const nx=n+rev(n);growth.push(String(nx).length-d.length);n=nx;}
 return{seed:String(seed),digits,mod11:Number(seed%11n),mod9:Number(seed%9n),firstPalindrome,orbit,rows,growth,lean_verified:false,original196_attachment:false};
}

function forwardFoldedDetailed(p) {
 let c=0; const d=[],carries=[0];
 for(const x of p){const y=x+c;d.push(y%10);c=Math.floor(y/10);carries.push(c);}
 if(c)d.push(c);
 return {row:d.map((v,i)=>v+d[d.length-1-i]),growth:c,carries};
}
function retainedFutureWindow(q) {
 const bits=[0,1,0,1,0,0,1,0,0],h0=[7,14,5,11,2,5,11],h1=[4,8,13,7,9,9,9];
 let row=q;const rows=[q],growth=[];
 for(let k=0;k<9;k++){
  if(k<7&&(row[0]!==h0[k]||row[1]!==h1[k]))return null;
  if(row.every(x=>x<=9))return null;
  const z=forwardFoldedDetailed(row);
  if(k===0&&z.carries[q.length-6]!==1)return null;
  if(z.growth!==bits[k])return null;
  row=z.row;rows.push(row);growth.push(z.growth);
 }
 if(!row.every(x=>x<=9))return null;
 return {rows,growth,terminal_width:row.length};
}

function inverseFoldedPrefix(q,limit=20000) {
 if(!q.length||q.some(v=>!Number.isInteger(v)||v<0||v>18))throw Error("invalid prefix");
 const found=[],seen=new Set();let truncated=false,examined=0;
 function add(p,growth,a,b){const key=p.join(",")+":"+growth+":"+a+":"+b;if(!seen.has(key)){seen.add(key);found.push({prefix:p,growth,low_carry:a,high_carry:b});if(found.length>=limit)truncated=true;}}
 function ng(i,a,b,p){if(truncated)return;examined++;if(i===q.length){add(p,0,a,b);return;}
 for(let x=i===0?1:0;x<=18;x++)for(let y=0;y<=1;y++)if(Math.floor((x+y)/10)===b&&(x+a)%10+(x+y)%10===q[i])ng(i+1,Math.floor((x+a)/10),y,[...p,x]);}
 function grow(i,a,b,p){if(truncated)return;examined++;if(i===q.length){add(p,1,a,b);return;}
 const prev=p[p.length-1];for(let x=0;x<=18;x++)for(let y=0;y<=1;y++)if(Math.floor((x+y)/10)===b&&(x+a)%10+(prev+b)%10===q[i])grow(i+1,Math.floor((x+a)/10),y,[...p,x]);}
 ng(0,0,0,[]);
 for(let x=1;x<=18;x++)for(let b=0;b<=1;b++)if(Math.floor((x+b)/10)===1&&x%10+1===q[0])grow(1,Math.floor(x/10),b,[x]);
 return {rows:found,examined,truncated};
}

function forwardPrefixChoices(p,growth) {
 const out=[];
 for(let middle=0;middle<=1;middle++){
  const b=Array(p.length+1).fill(0),a=[0];b[p.length]=middle;
  for(let i=p.length-1;i>=0;i--)b[i]=Math.floor((p[i]+b[i+1])/10);
  if(b[0]!==growth)continue;
  for(let i=0;i<p.length;i++)a.push(Math.floor((p[i]+a[i])/10));
  const q=p.map((x,i)=>growth?(i===0?x%10+1:(x+a[i])%10+(p[i-1]+b[i])%10):(x+a[i])%10+(x+b[i+1])%10);
  out.push({prefix:q,low:a[p.length],high:middle,low_carries:a,high_carries:b,growth});
 }
 return out;
}
function prefixFutureCompletion(p) {
 const bits=[0,1,0,1,0,0,1,0,0],h0=[7,14,5,11,2,5,11],h1=[4,8,13,7,9,9,9];let states=[{prefix:p,history:[]}],counts=[1];
 for(let t=0;t<9;t++){
  const next=new Map();
  for(const s of states){if(t<7&&(s.prefix[0]!==h0[t]||s.prefix[1]!==h1[t]))continue;
   for(const x of forwardPrefixChoices(s.prefix,bits[t])){if(t===0&&x.high_carries[6]!==1)continue;const k=x.prefix.join(",");if(!next.has(k))next.set(k,{prefix:x.prefix,history:[...s.history,x]});}
  }
  states=[...next.values()];counts.push(states.length);if(!states.length)break;
 }
 const survivors=states.filter(s=>s.history.length===9&&s.prefix.every(x=>x<=9));return{counts,survivors};
}

function searchCentralCompletion(width,depth,nodeLimit=20000) {
 const pref=[7,4,9,9,9,1,9,9,9,17,9],halfWidth=Math.floor(width/2),freePairs=halfWidth-pref.length;
 const limits=[...Array(freePairs).fill(19),...(width%2?[10]:[])],digits=limits.map(()=>0);
 const dead=new Set(),candidateRecords=[];let examined=0,residuePassed=0,totalNodes=0,solution=null,candidateCount=0,anyCap=false;
 function test(){
  examined++;const half=[...pref,...digits.slice(0,freePairs)],center=width%2?2*digits[freePairs]:null;
  if((2*half.reduce((a,b)=>a+b,0)+(center===null?0:center))%9!==1)return false;
  residuePassed++;const q=[...half,...(center===null?[]:[center]),...half.slice().reverse()];
  const future=retainedFutureWindow(q);if(!future)return false;candidateCount++;
  let nodes=0,leaves=0,residueReject=0,palReject=0,capped=false,truncated=false;
  function dfs(row,d){
   nodes++;totalNodes++;if(nodes>nodeLimit){capped=true;anyCap=true;return null;}
   if(d===0){leaves++;const w=realizeResidueZero(row,depth+10);if(!w){residueReject++;return null;}if(w.firstPalindrome!==depth+10){palReject++;return null;}return {chain:[row],witness:w};}
   const key=d+":"+row.join(",");if(dead.has(key))return null;const z=inverseFoldedRows(row,20000);if(z.truncated){truncated=true;anyCap=true;return null;}
   for(const p of z.rows){const x=dfs(p.row,d-1);if(x)return {...x,chain:[...x.chain,row]};if(capped)return null;}
   dead.add(key);return null;
  }
  const r=dfs(q,depth);candidateRecords.push({center:digits.map((v,i)=>i===freePairs?2*v:v),nodes,leaves,residueReject,palReject,capped,truncated,found:!!r});
  if(r){solution={target:q,future,center:digits.map((v,i)=>i===freePairs?2*v:v),...r};return true;}return false;
 }
 let finished=false;while(!finished){if(test())break;let j=digits.length-1;while(j>=0&&++digits[j]===limits[j]){digits[j]=0;j--;}if(j<0)finished=true;}
 return {schema:"p196-central-completion-nine-history-search-v2",width,depth,free_pairs:freePairs,center_parity:width%2,examined,residuePassed,candidateCount,totalNodes,exhausted_states:dead.size,complete:finished,anyCap,candidateRecords,solution,lean_verified:false,original196_attachment:false};
}

function searchCentralCompletionSlice(width,depth,firstCentral,nodeLimit=20000) {
 const pref=[7,4,9,9,9,1,9,9,9,17,9],halfWidth=Math.floor(width/2),freePairs=halfWidth-pref.length;
 const limits=[...Array(freePairs).fill(19),...(width%2?[10]:[])],digits=limits.map(()=>0);digits[0]=firstCentral;
 const dead=new Set(),candidateRecords=[];let examined=0,residuePassed=0,totalNodes=0,solution=null,candidateCount=0,anyCap=false;
 function test(){
  examined++;const half=[...pref,...digits.slice(0,freePairs)],center=width%2?2*digits[freePairs]:null;
  if((2*half.reduce((a,b)=>a+b,0)+(center===null?0:center))%9!==1)return false;
  residuePassed++;const q=[...half,...(center===null?[]:[center]),...half.slice().reverse()];
  const future=retainedFutureWindow(q);if(!future)return false;candidateCount++;
  let nodes=0,leaves=0,residueReject=0,palReject=0,capped=false,truncated=false;
  function dfs(row,d){
   nodes++;totalNodes++;if(nodes>nodeLimit){capped=true;anyCap=true;return null;}
   if(d===0){leaves++;const w=realizeResidueZero(row,depth+10);if(!w){residueReject++;return null;}if(w.firstPalindrome!==depth+10){palReject++;return null;}return {chain:[row],witness:w};}
   const key=d+":"+row.join(",");if(dead.has(key))return null;const z=inverseFoldedRows(row,20000);if(z.truncated){truncated=true;anyCap=true;return null;}
   for(const p of z.rows){const x=dfs(p.row,d-1);if(x)return {...x,chain:[...x.chain,row]};if(capped)return null;}
   dead.add(key);return null;
  }
  const r=dfs(q,depth);candidateRecords.push({center:digits.map((v,i)=>i===freePairs?2*v:v),nodes,leaves,residueReject,palReject,capped,truncated,found:!!r});
  if(r){solution={target:q,future,center:digits.map((v,i)=>i===freePairs?2*v:v),...r};return true;}return false;
 }
 let finished=false;while(!finished){if(test())break;let j=digits.length-1;while(j>=1&&++digits[j]===limits[j]){digits[j]=0;j--;}if(j<1)finished=true;}
 return {schema:"p196-central-completion-nine-history-search-v2",width,depth,first_central:firstCentral,free_pairs:freePairs,center_parity:width%2,examined,residuePassed,candidateCount,totalNodes,exhausted_states:dead.size,complete:finished,anyCap,candidateRecords,solution,lean_verified:false,original196_attachment:false};
}


function searchTenToFixedQ(target,inverse,realize,nodeLimit=20000){
 const stack=[{row:target,depth:10,entered:false,candidates:null,index:0}],dead=new Set(),visited=[],edges=[];let expanded=0,truncated=false,solution=null,leaves=0;
 while(stack.length&&expanded<nodeLimit&&!solution){
  const f=stack[stack.length-1],key=f.depth+":"+f.row.join(",");
  if(dead.has(key)){stack.pop();continue;}
  if(!f.entered){
   f.entered=true;expanded++;visited.push({depth:f.depth,row:f.row});
   if(f.depth===0){leaves++;const w=realize(f.row,20);if(w&&w.firstPalindrome===20){solution={witness:w,chain:stack.map(x=>x.row).reverse()};break;}dead.add(key);stack.pop();continue;}
   const z=inverse(f.row,20000);if(z.truncated){truncated=true;break;}f.candidates=z.rows;f.index=0;
  }
  if(f.index<f.candidates.length){const p=f.candidates[f.index++];edges.push({from:key,to:(f.depth-1)+":"+p.row.join(","),growth:p.growth});stack.push({row:p.row,depth:f.depth-1,entered:false,candidates:null,index:0});}
  else {dead.add(key);stack.pop();}
 }
 return{schema:"p196-new-width34-fixed-q-ten-history-search-v1",target,depth:10,node_limit:nodeLimit,expanded,leaves,truncated,node_cap_reached:!solution&&stack.length>0&&expanded>=nodeLimit,complete:stack.length===0,solution,visited,edges,dead:[...dead],resume_stack:stack,lean_verified:false,original196_attachment:false};
}

const target = [7,4,9,9,9,1,9,9,9,17,9,8,1,10,10,12,16,16,12,10,10,1,8,9,17,9,9,9,1,9,9,9,4,7];
const result = searchTenToFixedQ(target, inverseFoldedRows, realizeResidueZero, 20000);
console.log(JSON.stringify(result));
