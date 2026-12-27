function inspectGateLiterals(rows) {
 const result=[];
 for(const [name,x] of Object.entries(rows)){
  const bit=x.code%2, accepted=[];
  for(const q of x.rows){
   if(q.length!==(x.kind==="two"?14:15)||q.some(n=>!Number.isSafeInteger(n)||n<0||n>18))throw Error("literal");
   const gate=eta=>Math.floor((q[12]+(x.kind==="two"?
     Math.floor((q[13]+eta)/10):
     Math.floor((q[13]+Math.floor((q[14]+eta)/10))/10)))/10)===bit;
   const eta=[0,1].filter(gate);if(eta.length)accepted.push({q,eta});
  }
  result.push({name,code:x.code,kind:x.kind,original:x.rows.length,kept:accepted.length,removed:x.rows.length-accepted.length,accepted});
 }
 return result;
}