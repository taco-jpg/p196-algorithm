
function foldedStep(p) {
  let carry=0; const digits=[],cuts=[0];
  for(const x of p){ const z=x+carry; digits.push(z%10); carry=Math.floor(z/10); cuts.push(carry); }
  if(carry) digits.push(carry);
  return {row:digits.map((v,i)=>v+digits[digits.length-1-i]),growth:carry,cuts,digits};
}
function canonicalResidueZeroSplit(q) {
  const L=q.length,m=Math.floor(L/2);
  if(!L||q[0]<1||q.some((x,i)=>!Number.isInteger(x)||x<0||x>18||x!==q[L-1-i])||(L%2&&q[m]%2)) return null;
  let states=new Map([["0|0",{residue:0,asymmetric:false,path:[]}]]);
  for(let i=0;i<m;i++){
    const next=new Map();
    for(const st of states.values())for(let lo=Math.max(0,q[i]-9);lo<=Math.min(9,q[i]);lo++){
      const hi=q[i]-lo;if(i===0&&hi===0)continue;
      const contribution=(i%2===0?1:-1)*(L%2?lo+hi:lo-hi);
      const residue=((st.residue+contribution)%11+11)%11;
      const asymmetric=st.asymmetric||lo!==hi,key=residue+"|"+Number(asymmetric);
      if(!next.has(key))next.set(key,{residue,asymmetric,path:[...st.path,{lo,hi}]});
    }
    states=next;
  }
  const centerContribution=L%2?(m%2===0?1:-1)*(q[m]/2):0;
  const chosen=[...states.values()].find(st=>((st.residue+centerContribution)%11+11)%11===0&&st.asymmetric);
  if(!chosen)return null;
  const digits=Array(L).fill(0);
  chosen.path.forEach(({lo,hi},i)=>{digits[i]=lo;digits[L-1-i]=hi;});
  if(L%2)digits[m]=q[m]/2;
  const numeral=BigInt(digits.slice().reverse().join(""));
  if(numeral<=0n||numeral%11n!==0n||digits[L-1]===0||digits.some((x,i)=>x+digits[L-1-i]!==q[i]))throw Error("Canonical residue split mismatch");
  return {digits,numeral:String(numeral),mod11:Number(numeral%11n),mod9:Number(numeral%9n)};
}
function numericCertificate(split,chain,terminalStep=19) {
  const rev=n=>BigInt(String(n).split("").reverse().join(""));
  let n=BigInt(split.numeral),firstPalindrome=null;
  const numericRows=[],foldedRows=[],clocks=[],carryRows=[];
  for(let t=0;t<=terminalStep;t++){
    const d=Array.from(String(n),Number).reverse();
    const q=d.map((v,i)=>v+d[d.length-1-i]);
    if(t<chain.length&&JSON.stringify(q)!==JSON.stringify(chain[t]))throw Error("Inverse chain/numeral mismatch at "+t);
    if(n===rev(n)&&firstPalindrome===null)firstPalindrome=t;
    numericRows.push(String(n));foldedRows.push(q);
    if(t<terminalStep){
      const step=foldedStep(q),next=n+rev(n);
      const nd=Array.from(String(next),Number).reverse(),nq=nd.map((v,i)=>v+nd[nd.length-1-i]);
      if(JSON.stringify(nq)!==JSON.stringify(step.row)||nd.length-q.length!==step.growth)throw Error("Whole-row transition mismatch at "+t);
      clocks.push(step.growth);carryRows.push(step.cuts);n=next;
    }
  }
  return {seed:split.numeral,mod11:split.mod11,mod9:split.mod9,firstPalindrome,numericRows,foldedRows,clocks,carryRows};
}
function newSearchState(target,depth=9,maxNodes=20000,inverseLimit=20000) {
  return {target,depth,maxNodes,inverseLimit,nodes:0,leaves:0,exhausted:0,inverseExamined:0,inverseTruncated:0,memo:[],stack:[{row:target,depth,phase:"enter"}],status:"RUNNING",elapsedMs:0,leafRejections:{residue:0,divisible3:0,firstPalindrome:0},witness:null};
}
function advanceSearch(state,budgetMs=5000,budgetNodes=250,rootInverse=null) {
  const started=Date.now(),initialNodes=state.nodes,memo=new Set(state.memo);
  while(state.stack.length&&state.status==="RUNNING"){
    if(Date.now()-started>=budgetMs||state.nodes-initialNodes>=budgetNodes)break;
    const frame=state.stack[state.stack.length-1];
    const key=frame.depth+"|"+frame.row.join(",");
    if(frame.phase==="enter"){
      if(frame.depth===0){
        state.leaves++;
        const split=canonicalResidueZeroSplit(frame.row);
        if(!split)state.leafRejections.residue++;
        else if(split.mod9%3===0)state.leafRejections.divisible3++;
        else {
          const chain=state.stack.map(f=>f.row).reverse();
          const cert=numericCertificate(split,chain,19);
          if(cert.firstPalindrome===19&&cert.mod9===8){
            state.witness={chain,numeric:cert};state.status="COMPUTATIONAL_WITNESS";break;
          }
          state.leafRejections.firstPalindrome++;
        }
        state.stack.pop();continue;
      }
      if(memo.has(key)){state.stack.pop();continue;}
      if(state.nodes>=state.maxNodes){state.status="NODE_CAP_REACHED";break;}
      state.nodes++;
      const guidance=state.guidance?state.guidance[frame.depth].preceding_transition:null;
      const r=state.stack.length===1&&rootInverse?rootInverse:inverseFoldedRows(frame.row,state.inverseLimit,guidance);
      state.inverseExamined+=r.examined;state.inverseTruncated+=Number(r.truncated);
      frame.rows=r.rows;frame.index=0;frame.phase="iterate";
    }
    if(frame.phase==="iterate"){
      if(frame.index>=frame.rows.length){memo.add(key);state.exhausted++;state.stack.pop();continue;}
      const p=frame.rows[frame.index++];
      state.stack.push({row:p.row,depth:frame.depth-1,phase:"enter"});
    }
  }
  if(!state.stack.length&&state.status==="RUNNING")state.status=state.inverseTruncated?"EXHAUSTED_TRUNCATED_INVERSE":"EXHAUSTED_COMPLETE";
  state.memo=[...memo];state.elapsedMs+=Date.now()-started;
  return state;
}
