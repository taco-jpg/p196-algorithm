export function generateTenRankData(data) {
  const rows=data.new_rank_keys.map(k=>({word:k.split(",").map(Number),rank:data.rank[k]}))
    .sort((a,b)=>a.word.reduce((k,v)=>19*k+v,1)-b.word.reduce((k,v)=>19*k+v,1));
  rows.forEach((r,i)=>r.index=i);
  function tree(xs){if(!xs.length)return "RankTree.empty";const m=Math.floor(xs.length/2),r=xs[m];
    return "(RankTree.node "+r.word.reduce((k,v)=>19*k+v,1)+" "+JSON.stringify(r.word)+" "+r.rank+
      "\n  "+tree(xs.slice(0,m))+"\n  "+tree(xs.slice(m+1))+")";}
  function all(xs){if(!xs.length)return "True.intro";const m=Math.floor(xs.length/2),r=xs[m];
    return "⟨"+all(xs.slice(0,m))+", row_"+String(r.index).padStart(3,"0")+", "+all(xs.slice(m+1))+"⟩";}
  const declarations=rows.map(r=>"private theorem row_"+String(r.index).padStart(3,"0")+
    " :\n    checkNewRow "+JSON.stringify(r.word)+" "+r.rank+" = true := by\n  decide\n").join("\n");
  return {tree:"def newRankTree : RankTree :=\n  "+tree(rows)+"\n\n",
    declarations, checked:"theorem checked_new_rows :\n    newRankTree.All (fun p r => checkNewRow p r = true) := by\n  exact "+all(rows)+"\n\n",
    rows};
}
