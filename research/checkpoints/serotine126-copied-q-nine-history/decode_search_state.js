function decodeStrings(records){let previous="";return records.map(([n,s])=>{previous=previous.slice(0,n)+s;return previous;});}
function decodeSearchState(packed){
 return {...packed.metadata,memo:decodeStrings(packed.memo),stack:packed.stack.map(frame=>{
  const result={...frame};delete result.rows_frontcoded;
  if(frame.rows_frontcoded){
   const rows=decodeStrings(frame.rows_frontcoded);
   result.rows=rows.map((s,i)=>({row:s.split(",").map(Number),growth:frame.rows_frontcoded[i][2]}));
  }
  return result;
 })};
}
// The decoded status is NODE_CAP_REACHED. This file does not raise a budget or
// resume a search automatically. Preserve the current stopped state unchanged.
