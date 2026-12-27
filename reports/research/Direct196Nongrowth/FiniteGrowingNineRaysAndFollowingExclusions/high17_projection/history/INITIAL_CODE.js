function projectSeventeenZero(input,table){
 const {H}=new Function(input.hashSource+"return {H};")();
 if(H.textPin(input.tableRaw).git_blob!==input.table_pin.git_blob)throw Error("exact saved table mismatch");
 const rows=table.records.filter(r=>r.F[0]===17&&r.F[1]===0);
 const groups=new Map();
 for(const r of rows){
  const key=JSON.stringify({K8:r.K[0],J8:r.J[0],C8:r.C[0],B8:r.B[0]});
  if(!groups.has(key))groups.set(key,{eighth:JSON.parse(key),records:[],M8:new Set(),M9:new Set(),K9:new Set(),F9:new Set(),incoming9:new Set()});
  const g=groups.get(key);g.records.push(r);g.M8.add(r.M[0]);g.M9.add(r.M[1]);g.K9.add(r.K[1]);g.F9.add(r.F[2]);g.incoming9.add(JSON.stringify(["M","K","J","C","B"].map(x=>[r[x][3],r[x][6]])));
 }
 return{schema:"p196-high17-zero-saved-table-projection-v1",status:"DATA_ONLY_NECESSARY_LOCAL_STATES",table:input.table_pin,old_producer_runs:0,native:0,rows:rows.length,groups:[...groups.values()].map(g=>({...g,M8:[...g.M8].sort((a,b)=>a-b),M9:[...g.M9].sort((a,b)=>a-b),K9:[...g.K9].sort((a,b)=>a-b),F9:[...g.F9].sort((a,b)=>a-b),incoming9:[...g.incoming9].map(JSON.parse)}))};
}